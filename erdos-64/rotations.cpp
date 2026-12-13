// Endpoint search for the contracted cubic graph, described in Ears.md.
// Vertex 0 is the attachment. The other vertices may acquire one chord each.
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
#ifdef ROTATION_CONTROL
constexpr int N = 580;
#else
constexpr int N = 352;
#endif
using Set = std::bitset<N>;

bool permitted(int m) {
    if (m < 3) return false;
    int p = 1;
    while (p < 2*m) p *= 2;
    return p > 3*m;
}

struct Search {
    int n;
    int chord[N], left[N], right[N];
    Set free, initial[N], below[N], forward[3*N], backward[3*N];
    std::uint64_t nodes = 0;
    int depth = 0;
    bool seen[N] = {};
    std::array<int, 3> adj[N];
    std::vector<std::pair<int,int>> witness;
    explicit Search(int n) : n(n) {
        for (int i=0; i<n; ++i) {
            left[i] = right[i] = 0;
            chord[i] = -1;
            if (i) free.set(i);
            for (int j=0; j<n; ++j) {
                int d = std::abs(i-j);
                if (permitted(d+1) && permitted(n-d+1)) initial[i].set(j);
                if (j<i) below[i].set(j);
            }
        }
        for (int t=-n; t<=2*n; ++t)
            for (int x=0; x<n; ++x) {
                if (!permitted(t+x+1)) forward[N+t].set(x);
                if (!permitted(t-x+1)) backward[N+t].set(x);
            }
    }

    // Free labels exclude 0 and all chord ends, including the tentative y.
    // left and right link the remaining labels in increasing circular order.
    void put(int a) {
        int p = 0;
        while (right[p] && right[p] < a) p = right[p];
        int b = right[p];
        right[p] = left[b] = a;
        left[a] = p;
        right[a] = b;
        free.reset(a);
    }
    void take(int a) {
        right[left[a]] = right[a];
        left[right[a]] = left[a];
        free.set(a);
    }

    // Replace every stretch between consecutive marked vertices by a
    // path retaining at most the first and last interior vertices.
    // The compressed labels remain the original vertex labels.
    int open_end(int u, int remaining) {
        if (remaining == 1) return chord[u] < 0 ? u : -1;
        seen[u] = true;
        int result = -1;
        for (int v : adj[u]) if (v >= 0 && !seen[v]) {
            result = open_end(v, remaining-1);
            if (result >= 0) break;
        }
        seen[u] = false;
        return result;
    }
    int choose() {
        if (chord[1] < 0) return 1;
        if (chord[n-1] < 0) return n-1;
        int count = 0, u = 0;
        do {
            int v = right[u], b = v ? v : n;
            count += std::min(b-u,3);
            int i = u+1, j = b-1;
            adj[u][0] = i == n ? 0 : i;
            adj[u][2] = chord[u];
            adj[v][1] = j;
            if (i == j) adj[i] = {v,u,-1};
            if (i < j) {
                adj[i] = {j,u,-1};
                adj[j] = {v,i,-1};
            }
            u = v;
        } while (u);
        return open_end(0, count);
    }

    // At vertex u with l edges already walked, a proposed new endpoint x
    // inside the next rim stretch would close a cycle of length
    // l + distance_on_stretch(u,x) + 1. Only a simple path may rule out x.
    void filter(int u, int l, int came, Set& candidates) {
        seen[u] = true;
        for (int dir : {1,-1}) {
            if (dir == -came) continue;
            int v = dir == 1 ? right[u] : left[u];
            int a = dir == 1 ? u : v;
            int b = dir == 1 ? v : u;
            if (!b) b = n;
            if (b-a > 1) {
                Set interval = (b == n ? free : below[b]) & ~below[a];
                const Set& bad = dir == 1 ? forward[N+l-a] : backward[N+l+b];
                candidates &= ~(bad & interval);
                if (candidates.none()) break;
            }
            if (!seen[v]) filter(v, l+b-a, dir, candidates);
            if (candidates.none()) break;
        }
        int other = chord[u];
        if (candidates.any() && other >= 0 && !seen[other])
            filter(other, l+1, 0, candidates);
        seen[u] = false;
    }

    bool solve(int d) {
        ++nodes;
        depth = std::max(depth, d);
        int y = choose();
        if (y < 0) {
            for (int i=1; i<n; ++i) if (chord[i] > i)
                witness.emplace_back(i, chord[i]);
            return true;
        }
        Set choices = initial[y] & free;
        if (choices.none()) return false;
        put(y);
        filter(y, 0, 0, choices);
        for (int i=1; i<n && choices.any(); ++i) if (choices.test(i)) {
            choices.reset(i);
            put(i);
            chord[i] = y;
            chord[y] = i;
            if (solve(d+1)) return true;
            chord[i] = chord[y] = -1;
            take(i);
        }
        take(y);
        return false;
    }
};
}

#ifndef ROTATION_CONTROL
int main(int argc, char** argv) {
    for (int t=1; t<argc; ++t) {
        int n = std::stoi(argv[t]);
        if (n<3 || n>=N || !permitted(n)) return 2;
        auto start = std::chrono::steady_clock::now();
        auto s = std::make_unique<Search>(n);
        bool hit = s->solve(0);
        std::cout << n << ' ' << s->nodes << ' ' << s->depth << ' ' << hit << ' '
                  << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        for (auto [x,y] : s->witness) std::cout << ' ' << x << '-' << y;
        std::cout << std::endl;
    }
}
#endif
