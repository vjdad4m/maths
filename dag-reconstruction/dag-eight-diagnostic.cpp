// Independent exact exhaustive diagnostic; no Lean kernel replay is claimed.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif

using U = std::uint32_t;
using H = std::uint64_t;
constexpr U bit(int i,int j) { return U{1} << (j*(j-1)/2+i); }
constexpr U count_masks(int n) { return U{1} << (n*(n-1)/2); }

struct Swap {
    U blocked=0, later=0, earlier=0;
    int k=0;
    U apply(U m) const {
        const U a=(m^(m>>1)) & later;
        const U b=(m^(m>>k)) & earlier;
        return m^a^(a<<1)^b^(b<<k);
    }
};
static std::array<Swap,7> swaps(int n) {
    std::array<Swap,7> result{};
    for(int k=0;k<n-1;++k) {
        auto &s=result[k]; s.k=k; s.blocked=bit(k,k+1);
        for(int i=0;i<k;++i)s.earlier|=bit(i,k);
        for(int j=k+2;j<n;++j)s.later|=bit(k,j);
    }
    return result;
}
static U representative(std::vector<U> &parent, U x) {
    while (parent[x]!=x) {
        parent[x]=parent[parent[x]];
        x=parent[x];
    }
    return x;
}
static std::vector<U> canonical(int n) {
    auto moves=swaps(n);
    const U count=count_masks(n);
    std::vector<U> p(count);
    for(U x=0;x<count;++x) {
        U root=p[x]=x;
        for(int k=0;k<n-1;++k) {
            if(x & moves[k].blocked) continue;  // the two positions must be incomparable
            U y=moves[k].apply(x);
            if(y>=x) continue;  // apply each undirected swap once
            U r=representative(p,y);
            if(r<root) { p[root]=r; root=r; }
            else if(r>root) p[r]=root;
        }
        if(n==8 && ((x+1)&((U{1}<<25)-1))==0)
            std::cout << "canonicalizing eight: " << x+1 << '/' << count << std::endl;
    }
    return p;
}
static U remove_mask(int n,int p) {
    U result=0;
    for(int j=0;j<n;++j)
        for(int i=0;i<j;++i)
            if(i!=p && j!=p) result|=bit(i,j);
    return result;
}
static U extract(U x,U keep) {
#if defined(__BMI2__)
    return _pext_u32(x,keep);
#else
    U out=0, to=1;
    while(keep) {
        const U from=keep&(~keep+1);
        if(x&from) out|=to;
        keep^=from;
        to<<=1;
    }
    return out;
#endif
}
static H tag(U a) {
    H x=H(a)+0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
static U permute(U x,int n,int k) {
    U out=0;
    auto perm=[&](int i){return i==k?k+1:i==k+1?k:i;};
    for(int j=0;j<n;++j)
        for(int i=0;i<j;++i)
            if(x&bit(i,j)){
                const int a=perm(i),b=perm(j);
                if(a>b) std::abort();
                out|=bit(a,b);
            }
    return out;
}
static U erase_slow(U x,int n,int p) {
    U out=0;
    for(int j=0;j<n;++j)
        for(int i=0;i<j;++i)
            if(i!=p && j!=p && (x&bit(i,j)))out|=bit(i-(i>p),j-(j>p));
    return out;
}
int main(int argc,char **argv) {
    const int n=argc>=2?std::atoi(argv[1]):8;
    const bool direct=argc==3 && std::string_view(argv[2])=="--exact";
    if(n<4||n>8||argc>3||(argc==3&&!direct)){
        std::cerr<<"usage: dag-eight-diagnostic [4..8] [--exact]\n";return 2;
    }
    const std::array<U,9> published{1,1,2,6,31,302,5984,243668,20286025};
    const auto start=std::chrono::steady_clock::now();
    std::array<U,8> keep{};
    for(int p=0;p<n;++p)keep[p]=remove_mask(n,p);
    const auto moves=swaps(n);
    // Compare every local transformation on a fixed-order exhaustive low-bit
    // slice plus a repeatable sample covering the full mask width.
    const U all=count_masks(n), slice=std::min(all,U{1}<<16);
    for(U s=0;s<slice*2;++s) {
        const U x=s<slice?s:U(tag(s))&(all-1);
        for(int p=0;p<n;++p)if(extract(x,keep[p])!=erase_slow(x,n,p))std::abort();
        for(int k=0;k<n-1;++k)
            if(!(x&moves[k].blocked) && moves[k].apply(x)!=permute(x,n,k))std::abort();
    }
    auto prev=canonical(n-1);
    U prev_count=0;
    for(U x=0;x<prev.size();++x) {
        if(prev[x]==x) ++prev_count;
        else prev[x]=representative(prev,x);
    }
    if(prev_count!=published[n-1]) {std::cerr<<"card catalogue count mismatch\n";return 1;}
    auto current=canonical(n);
    auto exact_deck=[&](U x) {
        std::array<U,8> d{};
        for(int p=0;p<n;++p)d[p]=prev[extract(x,keep[p])];
        std::sort(d.begin(),d.end());
        return d;
    };
    if(direct) {
        std::vector<std::pair<std::array<U,8>,U>> full;
        full.reserve(published[n]);
        for(U x=0;x<all;++x)
            if(current[x]==x) full.emplace_back(exact_deck(x),x);
        std::vector<U>().swap(current);
        if(full.size()!=published[n]) return 1;
        std::sort(full.begin(),full.end());
        std::size_t pairs=0;
        for(std::size_t i=0;i<full.size();++i)
            for(std::size_t j=i+1;j<full.size()&&full[j].first==full[i].first;++j){
                ++pairs;
                std::cout<<"EXACT_DECK_COLLISION "<<full[i].second<<' '<<full[j].second<<std::endl;
            }
        std::cout<<"direct_sorted_decks "<<full.size()<<" exact_deck_pairs "<<pairs<<std::endl;
        return pairs==(n==4?2:0)?0:1;
    }
    std::vector<std::pair<H,U>> keys;
    keys.reserve(published[n]);
    for(U x=0;x<all;++x) {
        if(current[x]!=x)continue;
        H h=0;
        for(int p=0;p<n;++p)h+=tag(prev[extract(x,keep[p])]);
        keys.emplace_back(h,x);
    }
    std::vector<U>().swap(current);
    std::cout<<"topological_masks "<<all<<" card_classes "<<prev_count
             <<" graph_classes "<<keys.size()<<std::endl;
    if(keys.size()!=published[n]) {std::cerr<<"graph catalogue count mismatch\n";return 1;}
    std::sort(keys.begin(),keys.end());
    std::size_t hash_pairs=0, exact_pairs=0;
    H checksum=0;
    for(std::size_t i=0;i<keys.size();++i){
        auto [key,x]=keys[i];
        checksum=checksum*0x100000001b3ULL^(key+H(x));
        for(std::size_t j=i+1;j<keys.size() && keys[j].first==key;++j){
            ++hash_pairs;
            if(exact_deck(x)==exact_deck(keys[j].second)){
                std::cout<<"EXACT_DECK_COLLISION "<<x<<' '<<keys[j].second<<std::endl;
                ++exact_pairs;
            }
        }
    }
    std::cout<<"exact_deck_pairs "<<exact_pairs<<" hash_pairs_checked "<<hash_pairs
             <<" checksum "<<std::hex<<checksum<<std::dec
             <<" elapsed_seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
    return exact_pairs==(n==4?2:0)?0:1;
}
