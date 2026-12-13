// The non-rim edges below come from a Hamiltonian cycle in audit_endpoint.py.
// Exercise both implementations on every submatching in this positive control.
#define ROTATION_CONTROL
#include "rotations.cpp"
#include "rotations_direct.cpp"

int main() {
    constexpr int n = 577;
    constexpr int edges[][2] = {{1,290}, {2,320}, {257,321}, {258,575}, {289,576}};
    auto graph = std::make_unique<Search>(n);
    Direct d(n);
    auto& s = *graph;
    int pairs = 0;
    for (int mask=0; mask<32; ++mask) {
        for (int j=0; j<5; ++j) if (mask & (1<<j)) {
            auto [u,v] = edges[j];
            s.put(u);
            s.put(v);
            d.partner[u] = s.chord[u] = v;
            d.partner[v] = s.chord[v] = u;
        }
        int count = 0;
        int a = s.choose(), b = d.walk(0,1,nullptr,count);
        auto valid = [&](int x) {
            if (mask == 31) return x == -1;
            for (auto [u,v] : edges)
                if ((x == u || x == v) && d.partner[x] < 0) return true;
            return false;
        };
        if (!valid(a) || !valid(b)) throw std::logic_error("wrong endpoint");
        for (int j=0; j<5; ++j) if (!(mask & (1<<j))) {
            for (int u : edges[j]) {
                int v = edges[j][0]+edges[j][1]-u;
                Set possible = s.initial[u] & s.free;
                s.put(u);
                s.filter(u,0,0,possible);
                s.take(u);
                bool blocked[capacity];
                count = 0;
                for (int x=0; x<n; ++x) {
                    int r = std::abs(u-x);
                    blocked[x] = x==0 || d.partner[x]>=0 || r<=1 ||
                                 !d.good[r+1] || !d.good[n-r+1];
                    if (!blocked[x]) ++count;
                }
                if (count) d.walk(u,1,blocked,count);
                if (!possible.test(v) || blocked[v]) throw std::logic_error("lost witness");
                for (int x=0; x<n; ++x)
                    if (possible.test(x) == blocked[x]) throw std::logic_error("filters disagree");
                ++pairs;
            }
        }
        for (int j=0; j<5; ++j) if (mask & (1<<j)) {
            auto [u,v] = edges[j];
            d.partner[u] = d.partner[v] = s.chord[u] = s.chord[v] = -1;
            s.take(v);
            s.take(u);
        }
    }
    std::cout << "32 submatchings, " << pairs << " matching candidate sets" << std::endl;
}
