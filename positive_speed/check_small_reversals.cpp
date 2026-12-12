// Independent finite tests for Reversal.time_bound. Compile with C++17 and assertions on.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using Counts = std::array<int, 16>;

struct Projection {
    Counts plus{}, minus{};
    void record(int level, int sign) {
        (sign > 0 ? plus : minus)[level]++;
    }

    int residual() const {
        Counts a = plus, b = minus;
        int i = 0, j = 0;
        while (i < 16 && j < 16) {
            if (a[i] == 0 || i + 1 < j) { ++i; continue; }
            if (b[j] == 0 || j + 1 < i) { ++j; continue; }
            int k = std::min(a[i], b[j]);
            a[i] -= k;
            b[j] -= k;
        }
        int left = 0;
        for (int r = 0; r < 16; ++r) left += a[r] + b[r];
        return 2 * left;
    }

    // A subset of positive levels can only pair with negative levels at
    // distance 0 or 1. Count its excess, then use the fixed total difference
    // to bound unmatched turns of the other sign as well.
    int lower_bound() const {
        int balance = 0, deficit = 0;
        for (int r = 0; r < 16; ++r) balance += plus[r] - minus[r];
        for (unsigned mask = 0; mask < (1u << 16); ++mask) {
            unsigned near = mask | (mask << 1) | (mask >> 1);
            int diff = 0;
            for (int r = 0; r < 16; ++r) {
                if ((mask >> r) & 1) diff += plus[r];
                if ((near >> r) & 1) diff -= minus[r];
            }
            deficit = std::max(deficit, diff);
        }
        return 4 * deficit - 2 * balance;
    }
};

struct Result { int t, plus, minus; };

Result replay(int n, std::uint64_t board, int pos, int d, bool verify_minimum = false) {
    constexpr int dx[] = {1, 0, -1, 0}, dy[] = {0, 1, 0, -1};
    Projection sum, diff;
    int x = pos % n, y = pos / n, t = 0;
    for (;;) {
        int i = x + n * y;
        int next = (d + (((board >> i) & 1) ? 1 : 3)) % 4;
        board ^= std::uint64_t(1) << i;
        int u = x + dx[next], v = y + dy[next];
        ++t;
        if (u < 0 || v < 0 || u >= n || v >= n) break;
        int a = dx[d] - dx[next], b = dy[d] - dy[next];
        if (a == b) sum.record(x + y, a);
        else diff.record(x - y + n, a);
        x = u;
        y = v;
        d = next;
    }
    int rp = sum.residual(), rm = diff.residual();
    assert(t <= 1 + 4*n + n*n + 2*n*std::min(rp,rm));
    if (verify_minimum) {
        assert(rp == sum.lower_bound());
        assert(rm == diff.lower_bound());
    }
    return {t, rp, rm};
}

int main() {
    int count = 0;
    for (int n = 1; n <= 4; ++n) {
        int longest = 0, largest = 0;
        for (int m = 0; m < (1 << (n*n)); ++m)
            for (int p = 0; p < n*n; ++p)
                for (int d = 0; d < 4; ++d) {
                    auto r = replay(n, m, p, d);
                    ++count;
                    longest = std::max(longest, r.t);
                    largest = std::max(largest, std::min(r.plus, r.minus));
                }
        std::cout << "N=" << n << " max time " << longest << " max smaller residual "
                  << largest << " cumulative runs " << count << '\n';
    }
    assert(count == 4213000);
    // Row-major order, bottom row first. Start at (6,7) pointing north.
    const char* bits = "1111100110111101111110001110000111001011110111001000011011100000";
    std::uint64_t board = 0;
    for (int i = 0; i < 64; ++i) board |= std::uint64_t(bits[i] - '0') << i;
    auto r = replay(8, board, 62, 1, true);
    assert(r.t == 354 && r.plus == 66 && r.minus == 68);
    std::cout << "N=8 example, t=" << r.t << " best residuals " << r.plus << " and " << r.minus << '\n';
}
