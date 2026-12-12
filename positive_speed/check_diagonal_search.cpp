// Heuristic first-exit search, C++17. The CSV records are replayable seeds.
// Pose (0,y) faces east. Each row lists x in increasing order, bottom row first.
// Counts omit the turn on the exit move. No time cutoff and no external driver.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>

using Board = std::array<unsigned char, 32*32>;
struct Trial {
    int t = 0, plus = 0, minus = 0, center = 0;
    int score(bool both) const { return both ? std::min(plus,minus) : center; }
};

Trial play(const Board& initial, int n, int y) {
    int x = 0, dx = 1, dy = 0;
    Board board = initial;
    int up[64]{}, down[64]{};
    Trial out;
    for (;;) {
        int i = x + n*y;
        int f = 2*board[i]-1;
        board[i] ^= 1;
        int nx = -dy*f, ny = dx*f;
        dx = nx; dy = ny;
        ++out.t;
        if (x+dx < 0 || x+dx >= n || y+dy < 0 || y+dy >= n) break;
        ++up[x+y]; ++down[x-y+n-1];
        x += dx; y += dy;
    }
    out.plus = *std::max_element(up, up+2*n-1);
    out.minus = *std::max_element(down, down+2*n-1);
    out.center = down[n-1];
    assert(out.t <= 1+(2*n-1)*std::min(out.plus,out.minus));
    return out;
}

void search(int n, bool both, int restarts, int steps) {
    std::mt19937 random(20261211 + 2*n + int(both));
    Board best{}, current{};
    int bestY = 0;
    Trial record;
    for (int k=0; k<restarts; k++) {
        int y = random()%n;
        for (int i=0; i<n*n; i++) current[i] = random()%2;
        int last = 0;
        for (int j=0; j<steps; j++) {
            int changes[12], m = 1;
            while (m<12 && random()%2) m++;
            for (int a=0; a<m; a++) {
                changes[a] = random()%(n*n);
                current[changes[a]] ^= 1;
            }
            Trial z = play(current,n,y);
            if (z.score(both) > record.score(both)) {
                record = z; best = current; bestY = y;
            }
            // Integer scores. Temperature falls from 2.5 to 0.5.
            double temperature = 2.5 - 2.0*j/steps;
            if (z.score(both) >= last ||
                random()/4294967296.0 < std::exp((z.score(both)-last)/temperature)) {
                last = z.score(both);
            } else {
                for (int a=0; a<m; a++) current[changes[a]] ^= 1;
            }
        }
    }
    std::cout << (both ? "both" : "center") << ',' << n << ',' << bestY << ','
              << record.t << ',' << record.plus << ',' << record.minus << ',' << record.center << ',';
    for (int i=0; i<n*n; i++) std::cout << int(best[i]);
    std::cout << std::endl;
}

int main(int argc, char** argv) {
    int restarts = argc>1 ? std::atoi(argv[1]) : 32;
    int steps = argc>2 ? std::atoi(argv[2]) : 20000;
    if (restarts<=0 || steps<=0) return 2;
    std::cout << "objective,N,y,t,plus,minus,center,bits\n";
    for (int n : {6,8,9,10,11,12,14,16,20,24,32})
        for (bool both : {false,true}) search(n,both,restarts,steps);
}
