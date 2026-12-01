#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
using U=uint32_t;
using W=uint64_t;
constexpr int ix(int a,int b){return b*(b-1)/2+a;}
struct G {
 unsigned in[8]{};
 unsigned n;
 G(unsigned k,U x):n(k){
  for(unsigned j=1;j<n;++j)in[j]=(x>>(j*(j-1)/2))&((1u<<j)-1);
 }
 void dfs(const int *ord,unsigned todo,U code,std::vector<U>& iso,unsigned d=0) const {
  if(!todo){iso.push_back(code);return;}
  while(todo){
   // For the next level, the entire original pool (not this loop's suffix).
   unsigned v=__builtin_ctz(todo); todo&=todo-1;
   if(in[v]&((1u<<n)-1)){
    unsigned missing=in[v];
    for(unsigned i=0;i<d;++i)missing&=~(1u<<ord[i]);
    if(missing)continue;
   }
   int o[8];std::copy_n(ord,d,o);o[d]=v;
   U a=0,remain=(1u<<n)-1;
   for(unsigned i=0;i<d;++i){if((in[v]>>o[i])&1)a|=1u<<ix(i,d);remain&=~(1u<<o[i]);}
   remain&=~(1u<<v);
   dfs(o,remain,code|a,iso,d+1);
  }
 }
 U card(unsigned v) const {
  U x=0;
  for(unsigned j=1;j<n;++j)if(j!=v)for(unsigned i=0;i<j;++i)
   if(i!=v&&((in[j]>>i)&1))x|=1u<<ix(i-(i>v),j-(j>v));
  return x;
 }
};
struct Hash {
 size_t operator()(const std::array<U,8>& a) const {
  W h=0x39aab7be4c773017ULL;
  for(auto v:a){h^=v+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}
  h^=h>>30;h*=0xbf58476d1ce4e5b9ULL;h^=h>>27;h*=0x94d049bb133111ebULL;return h^(h>>31);
 }
};
int main(int argc,char **argv){
 unsigned maxn=argc<2?7:atoi(argv[1]);
 std::vector<U> prev;
 for(unsigned n=1;n<=maxn;++n){
  U total=1u<<(n*(n-1)/2);std::vector<U> can(total,~0u);
  std::unordered_map<std::array<U,8>,U,Hash> decks;
  if(n==8)decks.reserve(20300000);
  std::vector<U> iso;
  U classes=0;
  for(U c=0;c<total;++c)if(can[c]==~0u){
   ++classes;
   G g(n,c);int ord[8]{};iso.clear();g.dfs(ord,(1u<<n)-1,0,iso);
   for(U x:iso){if(x<c){printf("canonical failure %u %u %u\n",n,c,x);return 2;}can[x]=c;}
   if(n>=2){
    std::array<U,8> deck{};
    for(unsigned v=0;v<n;++v)deck[v]=prev[g.card(v)];
    std::sort(deck.begin(),deck.begin()+n);
    auto [it,new_]=decks.emplace(deck,c);
    if(!new_&&n>=5){
     printf("COUNTEREXAMPLE order=%u codes=%u,%u\n",n,it->second,c);return 0;
    }
   }
  }
  printf("n=%u labeled upper triangular=%u iso classes=%u decks=%zu\n",n,total,classes,decks.size());fflush(stdout);
  prev.swap(can);
 }
}
