// Untrusted offline generator. Replay must independently check all rows.
#define main six_main
#include "dag-six-generate.cpp"
#undef main
#include <unordered_map>
#include <cstring>
array<uint64_t,32768> tags;
uint64_t scramble(uint64_t a){
    a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL;
    return a^(a>>31);
}
uint64_t seven_key(int m){
    uint64_t s=0; for(int p=0;p<7;p++)s+=tags[del(m,7,p)];return s;
}
array<int,7> color7(int m){
    array<int,7> d{};
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(arc(m,i,j)){d[i]+=8;d[j]++;}
    return d;
}
bool findIso7(int m,int r,uint32_t& witness){
    auto a=color7(m), b=color7(r);
    array<int,7> order{0,1,2,3,4,5,6}, p{};
    array<int,7> candidate{};
    for(int i=0;i<7;i++)for(int j=0;j<7;j++)if(a[i]==b[j])candidate[i]|=1<<j;
    sort(order.begin(),order.end(),[&](int i,int j){return __builtin_popcount((unsigned)candidate[i])<__builtin_popcount((unsigned)candidate[j]);});
    auto go = [&](auto &&self,int level,int used)->bool {
        if(level==7)return true;
        int i=order[level], opts=candidate[i]&~used;
        while(opts){
            int j=__builtin_ctz((unsigned)opts);opts&=opts-1;bool ok=true;
            for(int ix=0;ix<level;ix++){
                int x=order[ix],y=p[x];
                if(arc(m,i,x)!=arc(r,j,y)||arc(m,x,i)!=arc(r,y,j)){ok=false;break;}
            }
            if(ok){p[i]=j;if(self(self,level+1,used|(1<<j)))return true;}
        }
        return false;
    };
    if(!go(go,0,0)) return false;
    witness=0;
    for(int i=6;i>=0;i--) witness=7*witness+p[i];
    return true;
}
static void put32(std::ostream& out,uint32_t x){
    for(int j=0;j<4;j++)out.put(char((x>>(8*j))&255U));
}
static void put64(std::ostream& out,uint64_t x){
    for(int j=0;j<8;j++)out.put(char((x>>(8*j))&255ULL));
}
int main(int argc,char **argv){
    if(argc!=2){cerr<<"usage: dag-seven-generate OUTPUT_DATA_FILE"<<endl;return 2;}
    for(int i=0;i<1024;i++)dk[i]=score(deck5(i),1234567);
    for(int i=0;i<32768;i++)tags[i]=scramble(deck6(i)+0x9e3779b97f4a7c15ULL);
    unordered_map<uint64_t,int> repr;
    repr.reserve(300000);
    vector<uint32_t> certificates(1<<21);
    for(int i=0;i<(1<<21);i++){
        int r=repr.try_emplace(seven_key(i),i).first->second;
        if(!findIso7(i,r,certificates[i])){
            cerr<<"nonisomorphic fingerprint collision "<<i<<' '<<r<<'\n';
            return 1;
        }
        if(i%131072==131071)cout<<"checked "<<i+1<<", distinct "<<repr.size()<<endl;
    }
    vector<pair<uint64_t,int>> sorted(repr.begin(),repr.end());
    sort(sorted.begin(),sorted.end());
    ofstream out(argv[1],ios::binary);
    if(!out){cerr<<"could not write certificate file"<<endl;return 2;}
    out.write("DAG7CERT",8);
    put32(out,(uint32_t)sorted.size());
    for(uint64_t t : tags)put64(out,t);
    for(uint32_t p : certificates)put32(out,p);
    for(auto [key,rep]:sorted){put64(out,key);put32(out,rep);}
    return out.good()?0:2;
}
