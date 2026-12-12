// Test exact resets of a periodic crossing schedule followed by a trigger.
// See AMPLIFICATION.md for the model and the meaning of a successful scan.
// Build with c++ -std=c++17 -O3 check_amplification.cpp -o /tmp/amplification
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Word = std::uint64_t;
void check(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

// Store the crossing rows divided by two in chronological order. Their parity
// alternates with a known initial phase. A leading 1 distinguishes empty words.
constexpr Word empty = 1;
int bits(Word x) {
    // x is always nonzero. Both GCC and Clang support this built-in in C++17.
    return 63 - __builtin_clzll(x);
}
Word first(Word x, int n) { return x >> (bits(x) - 2*n); }
Word last(Word x, int n) {
    Word top = Word(1) << (2*n);
    return top | (x & (top - 1));
}
Word concat(Word a, Word b) {
    int k = bits(b);
    check(bits(a) + k < 64, "word overflow");
    return (a << k) | (b ^ (Word(1) << k));
}

// A node records the primitive periodic word and the unabsorbed trigger.
struct Node {
    Word period, trigger;
    bool operator==(const Node &o) const {
        return period == o.period && trigger == o.trigger;
    }
};
struct Hash {
    std::size_t operator()(Node x) const {
        return x.period*0xfc576d3167086865ULL + x.trigger*0x72d19e4bd3357d67ULL;
    }
};
struct Seam {
    Word root, front = empty, back = empty;
    int weight, per_base, rotation_cost = 0;

    explicit Seam(Word tape, int first_parity) {
        // Find the shortest even-length word P whose power is the tape.
        int n = bits(tape)/2;
        check(n > 0 && !(n % 2), "bad base length");
        int m = 2;
        for (; m <= n; m += 2) {
            if (n % m) continue;
            Word p = first(tape,m), test = empty;
            for (int i = 0; i < n; i += m) test = concat(test,p);
            if (test == tape) break;
        }
        check(m <= n, "missing primitive root");
        Word p = first(tape,m);
        // Counts on the two extreme rows of P determine the unit of gain.
        int count[8] = {};
        for (int i = 0; i < m; ++i) {
            int y = int(first(p,i+1) & 3)*2 + (first_parity ^ (i&1));
            ++count[y];
        }
        int lo = 0, hi = 7;
        while (!count[lo]) ++lo;
        while (!count[hi]) --hi;
        check(lo < hi, "empty height span");
        weight = count[lo] + count[hi];
        per_base = weight * (n/m);

        // Rotate to the least word starting on an even row. If P = AB,
        // P^k F is cyclically (BA)^(k-1) B F A. Record that lost copy.
        root = 0;
        for (int i = first_parity; i < m; i += 2) {
            Word a = first(p,i), b = last(p,m-i), candidate = concat(b,a);
            if (root && candidate >= root) continue;
            root = candidate;
            if (i) {
                front = b;
                back = a;
                rotation_cost = weight;
            }
        }
        check(root != 0, "missing even phase");
    }

    Node strip(Word f, int &offset) const {
        Word x = concat(concat(front,f),back);
        int m = bits(root)/2;
        offset = -rotation_cost;
        while (bits(x) >= 2*m && first(x,m) == root) {
            x = last(x,bits(x)/2-m);
            offset += weight;
        }
        while (bits(x) >= 2*m && last(x,m) == root) {
            x >>= 2*m;
            offset += weight;
        }
        check(bits(x)%4 == 0, "invalid trigger parity");
        return {root,x};
    }
};

struct Schedule { Word l, r; };
class Scan {
    int h, max_one, max_sum, max_tail;
    std::vector<std::vector<Schedule>> schedules;
    std::unordered_map<Node,int,Hash> value;
    int peak = 0;
    std::uint64_t resets = 0, tested = 0, kept = 0, positive = 0;
    bool changed = false;

    // Every visit starts with a horizontal arrival, moves vertically once
    // and ends with a horizontal departure. The next visit starts on that
    // departure side. No assumption about which exterior routes exist.
    void visit(int start_side, int start_mask, int side, int mask,
               Word l, Word r, int depth) {
        if (side == start_side && mask == start_mask && l != empty && r != empty) {
            schedules[depth].push_back({l,r});
            ++resets;
        }
        if (depth == max_one) return;
        for (int y = 0; y < h; y += 2) {
            bool black = ((mask >> y) & 1);
            bool up = black != (side == 1);
            int z = y + (up ? 1 : -1);
            if (z < 0 || z >= h) continue;
            bool second = ((mask >> z) & 1);
            bool right = second != up;
            Word a = l, b = r;
            // Reflect right-side row labels into the next column's frame.
            if (side == 0) a = 4*a + y/2;
            else b = 4*b + (h-1-y)/2;
            if (right) b = 4*b + (h-1-z)/2;
            else a = 4*a + z/2;
            visit(start_side,start_mask,right,mask ^ (1<<y) ^ (1<<z),a,b,depth+1);
        }
    }

    void edge(const Seam &a, const Seam &b, Schedule f) {
        ++tested;
        int x, y;
        Node left = a.strip(f.l,x), right = b.strip(f.r,y);
        if (bits(left.trigger) > 4*max_tail || bits(right.trigger) > 4*max_tail) return;
        ++kept;
        int gain = y-x;
        if (gain > 0) ++positive;
        auto it = value.find(left);
        int candidate = (it == value.end() ? 0 : it->second) + gain;
        if (candidate <= 0) return;
        int &target = value[right];
        if (target >= candidate) return;
        target = candidate;
        changed = true;
        if (target > peak) peak = target;
    }

    void pass() {
        changed = false;
        resets = tested = kept = positive = 0;
        for (int side = 0; side <= 1; ++side) {
            for (int mask = 0; mask < (1<<h); ++mask) {
                for (auto &v : schedules) v.clear();
                visit(side,mask,side,mask,empty,empty,0);
                for (int d = 2; d <= max_one; ++d) for (auto base : schedules[d]) {
                    Seam l(base.l,side), r(base.r,side);
                    check(l.per_base == r.per_base, "extreme count mismatch");
                    for (int j = 2; j <= std::min(max_one,max_sum-d); ++j)
                        for (auto trigger : schedules[j]) edge(l,r,trigger);
                }
            }
        }
    }

public:
    Scan(int height, int each, int total, int tail = 15)
        : h(height), max_one(each), max_sum(total), max_tail(tail), schedules(each+1) {
        // At most 14 visits per raw word. On each edge both schedules
        // touch both seams, so a trigger plus a rotation uses at most
        // 2*(max_sum-2) row symbols, i.e. 56 data bits at max_sum=16.
        check(h >= 2 && h <= 8 && h%2 == 0 && each >= 2 && each <= 14 &&
              total <= 16 && total >= 4, "unsupported dimensions");
    }
    void run() {
        // A complete pass with no changes directly verifies every inequality.
        // The cap only stops unsuccessful attempts. Exceeding it is an error.
        for (int i = 1; i <= 64; ++i) {
            pass();
            if (changed) continue;
            check(tested && kept && positive, "vacuous test");
            std::cout << h << ' ' << max_one << ' ' << max_sum << ' ' << max_tail
                      << ' ' << resets << ' ' << tested << ' ' << kept << ' '
                      << positive << ' ' << value.size() << ' ' << peak << ' '
                      << i << " OK\n" << std::flush;
            return;
        }
        throw std::runtime_error("no verified potential within 64 passes");
    }
};
} // namespace

int main(int argc, char **argv) {
    bool deep = argc == 2 && std::string(argv[1]) == "--deep";
    check(argc == 1 || deep, "usage: check_amplification [--deep]");
    std::cout << "height each total tail resets tested retained positive labels gain passes\n";
    Scan(4,14,16).run();
    Scan(6,14,16).run();
    Scan(8,10,12).run();
    if (deep) Scan(8,10,16,3).run();
}
