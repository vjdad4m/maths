// Induced-prefix enumeration for Erdős #64. See README.md for completeness.
// Build with a C++17 compiler and OpenMP. The default search is through 32.
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
using Set = std::uint64_t;
constexpr int max_order = 36;
constexpr int split_at = 12;
constexpr Set bit(int i) { return Set{1} << i; }
int size(Set s) { return __builtin_popcountll(s); }
int low(Set s) { return __builtin_ctzll(s); }   // s != 0
int high(Set s) { return 63 - __builtin_clzll(s); }

struct Graph { Set adj[max_order]{}; };
struct State {
    int n;
    Set open;   // vertices with at least one slot for a later neighbour
    Set two;    // vertices with two slots, a subset of open
    bool spare; // one non-root vertex may still surrender one slot
    Set allowed; // eligible older partners of the next vertex, by sibling order
};
struct Job { Graph g; State s; };
struct Stats {
    std::uint64_t nodes[max_order+1]{}, hits[max_order+1]{};
    void merge(const Stats &other) {
        for (int i = 1; i <= max_order; ++i) {
            nodes[i] += other.nodes[i];
            hits[i] += other.hits[i];
        }
    }
};
struct Options { int n = 32, cap = 16; bool plain = false, emit = false; };

struct Search {
    const Options opt;
    Graph g{};
    Stats stats{};
    std::vector<Job> *jobs = nullptr;

    // All previous edges are fixed. Adding a vertex creates a forbidden
    // cycle iff two of its neighbours already have a simple 2-, 6- or
    // 14-edge path between them. 'seen' includes the current endpoint.
    template<int depth = 0>
    void exclude(int v, Set seen, Set &ok) const {
        Set next = g.adj[v] & ~seen;
        if constexpr (depth == 1 || depth == 5 || depth == 13) ok &= ~next;
        if constexpr (depth < 13) {
            if constexpr (depth == 1 || depth == 5)
                if (opt.cap <= depth + 3) return;
            while (next && ok) {
                const int w = low(next);
                next &= next-1;
                exclude<depth+1>(w, seen | bit(w), ok);
            }
        }
    }

    Set compatible(int v, Set ok) const {
        if (ok && opt.cap) exclude(v, bit(v), ok);
        return ok;
    }

    void visit(State s) {
        if (jobs && s.n == split_at) {
            jobs->push_back({g,s});
            return;
        }
        const auto [n, open, two, spare, allowed] = s;
        ++stats.nodes[n];
        if (!open) {
            if (!spare) {
                ++stats.hits[n];
                if (opt.emit) { // restricted to the serial small-order tests
                    std::cout << "graph " << n;
                    for (int i = 0; i < n; ++i) std::cout << ' ' << g.adj[i];
                    std::cout << '\n';
                }
            }
            return;
        }
        if (size(open) + size(two) > 3*(opt.n-n) + int(spare)) return;
        const int v = low(open);
        const Set rest = open ^ bit(v);
        // The root has target degree 2 from the beginning. Any other
        // defect is identified only when we decline its last free slot.
        if (v && spare && !(two & bit(v))) visit({n,rest,two,false,~Set{0}});
        if (n == opt.n) return;

        // Branch on the entire set of older neighbours of vertex n.
        const bool first_child = two & bit(v);
        auto extend = [&](Set extra) {
            const Set parents = bit(v) | extra;
            g.adj[n] = parents;
            for (Set t = parents; t; t &= t-1) g.adj[low(t)] |= bit(n);
            Set o = open & ~(parents & ~two);
            Set d = two & ~parents;
            if (size(parents) < 3) o |= bit(n);
            if (size(parents) == 1) d |= bit(n);
            Set allow = ~Set{0};
            if (first_child && !opt.plain) {
                // Among two children take the one whose largest other
                // old neighbour has the larger label first. They may
                // also be adjacent to each other.
                allow = bit(n) | (extra ? bit(high(extra)+1)-1 : 0);
            }
            visit({n+1,o,d,spare,allow});
            for (Set t = parents; t; t &= t-1) g.adj[low(t)] ^= bit(n);
        };
        extend(0);
        Set candidates = compatible(v, rest & allowed);
        // For the first of two children prefer the highest twin, so
        // swapping twins never decreases the ceiling for the next child.
        auto take = [first_child](Set &xs) {
            int i = first_child ? high(xs) : low(xs);
            xs ^= bit(i);
            return i;
        };
        Set last = 0;
        while (candidates) {
            int a = take(candidates);
            if (!opt.plain && last == g.adj[a]) continue;
            last = g.adj[a];
            extend(bit(a));
            Set others = compatible(a,candidates);
            Set prev = 0;
            while (others) {
                int b = take(others);
                if (!opt.plain && prev == g.adj[b]) continue;
                prev = g.adj[b];
                extend(bit(a) | bit(b));
            }
        }
    }
};

int number(std::string_view s) {
    int v;
    auto p = std::from_chars(s.data(),s.data()+s.size(),v);
    if (p.ec != std::errc{} || p.ptr != s.data()+s.size()) return -1;
    return v;
}
} // namespace

int main(int argc,char **argv) {
    Options opt;
    if (argc > 1) opt.n = number(argv[1]);
    if (argc > 2) opt.cap = number(argv[2]);
    for (int i = 3; i < argc; ++i) {
        std::string_view arg(argv[i]);
        if (arg == "--plain") opt.plain = true;
        else if (arg == "--emit") opt.emit = true;
        else opt.n = -1;
    }
    if (opt.n < 4 || opt.n > max_order || (opt.emit && opt.n > 8) ||
        (opt.cap != 0 && opt.cap != 4 && opt.cap != 8 && opt.cap != 16)) {
        std::cerr << "usage: induced [4..36 [0|4|8|16 [--plain] [--emit (n<=8)]]]\n";
        return 2;
    }
    std::vector<Job> jobs;
    Search master{opt};
    master.jobs = &jobs;
    master.visit({1,1,1,true,~Set{0}});
    #pragma omp parallel
    {
        Search worker{opt};
        #pragma omp for schedule(dynamic,1)
        for (std::size_t i = 0; i < jobs.size(); ++i) {
            worker.g = jobs[i].g;
            worker.visit(jobs[i].s);
        }
        #pragma omp critical
        master.stats.merge(worker.stats);
    }
    std::cout << "through=" << opt.n << " cap=" << opt.cap
              << " plain=" << opt.plain << " jobs=" << jobs.size() << '\n';
    std::uint64_t total = 0;
    for (int n = 1; n <= opt.n; ++n) {
        total += master.stats.nodes[n];
        if (n >= 4 && n%2 == 0) std::cout << "n=" << n << " hits=" << master.stats.hits[n] << '\n';
    }
    std::cout << "nodes=" << total << '\n';
    return std::cout ? 0 : 1;
}
