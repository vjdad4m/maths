// Independent full-rim check of the rotation search. No bit masks,
// interval filters, path compression or imported proof data.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {
#ifdef ROTATION_CONTROL
constexpr int capacity = 580;
#else
constexpr int capacity = 520;
#endif
bool admissible(int m) {
    for (int p = 4; p <= 3*m; p *= 2)
        if (p >= 2*m) return false;
    return m >= 3;
}

struct Direct {
    int n;
    int partner[capacity];
    bool good[capacity+1], used[capacity]{};
    int best = 0;
    std::uint64_t nodes = 0;

    explicit Direct(int n) : n(n) {
        std::fill_n(partner,n,-1);
        for (int i=0; i<=n; ++i) good[i] = admissible(i);
    }

    int step(int v, int dir) const {
        int z = v+dir;
        return z<0 ? n-1 : z==n ? 0 : z;
    }

    // Follow every simple path. From a vertex reached by a chord or at
    // the start we can go either way. After a rim step, continue along
    // the rim or use the chord. The straight runs use an ordinary loop.
    // blocked is null when looking for an unfinished endpoint.
    int walk(int v, int length, bool* blocked, int& count) {
        used[v] = true;
        for (int dir : {-1,1}) {
            int a = step(v,dir), k = length+1;
            int result = -1;
            while (!used[a]) {
                used[a] = true;
                if (blocked) {
                    // k counts vertices. Closing the path gives a k-cycle.
                    if (!good[k] && !blocked[a]) {
                        blocked[a] = true;
                        if (--count == 0) result = 0;
                    }
                } else if (k == n && partner[a] < 0) result = a;
                int b = partner[a];
                if (result < 0 && b >= 0 && !used[b]) {
                    result = walk(b, k+1, blocked, count);
                }
                a = step(a,dir);
                ++k;
                if (result >= 0) break;
            }
            while (--k > length) {
                a = step(a,-dir);
                used[a] = false;
            }
            if (result >= 0) {
                used[v] = false;
                return result;
            }
        }
        used[v] = false;
        return -1;
    }

    bool search(int depth) {
        ++nodes;
        best = std::max(best,depth);
        int count = 0;
        int y = walk(0,1,nullptr,count);
        if (y < 0) return true;
        bool blocked[capacity];
        for (int x=0; x<n; ++x) {
            int d = std::abs(y-x);
            blocked[x] = x==0 || partner[x]>=0 || d<=1 || !good[d+1] || !good[n-d+1];
            if (!blocked[x]) ++count;
        }
        if (!count) return false;
        walk(y,1,blocked,count);
        if (!count) return false;
        for (int x=n-1; x>0; --x) if (!blocked[x]) {
            partner[y] = x;
            partner[x] = y;
            if (search(depth+1)) return true;
            partner[x] = partner[y] = -1;
        }
        return false;
    }
};
}

#ifndef ROTATION_CONTROL
int main(int argc, char** argv) {
    for (int t=1; t<argc; ++t) {
        int n = std::stoi(argv[t]);
        if (n<3 || n>=capacity || !admissible(n)) return 2;
        auto start = std::chrono::steady_clock::now();
        Direct graph(n);
        bool hit = graph.search(0);
        std::cout << n << ' ' << graph.nodes << ' ' << graph.best << ' ' << hit << ' '
                  << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()
                  << std::endl;
    }
}
#endif
