// Offline witness generator. The resulting data are not trusted by Lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
int bit(int i,int j){return j*(j-1)/2+i;}
bool arc(int m,int i,int j){return i<j && ((m>>bit(i,j))&1);}
int del(int m,int n,int p){
   int out=0;
   for(int j=0;j<n-1;j++)for(int i=0;i<j;i++)
      if(arc(m,i+(i>=p),j+(j>=p)))out|=1<<bit(i,j);
   return out;
}
constexpr uint64_t small=65521, big=4294967291ULL;
int word(int m){
   int d[4]{};
   for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(arc(m,i,j)){d[i]+=4;d[j]++;}
   int t[272];t[0]=1;
   for(int i=1;i<272;i++)t[i]=t[i-1]*64%small;
   int out=0;
   for(int i=0;i<4;i++){out+=t[d[i]];for(int j=0;j<4;j++)if(arc(m,i,j))out+=t[16+16*d[i]+d[j]];}
   return out%small;
}
int deck5(int m){int out=0;for(int p=0;p<5;p++)out+=word(del(m,5,p));return out%small;}
uint64_t score(int k,int seed){
   uint64_t a=k+seed,b=a*a%big;
   return ((b*b%big)*a)%big;
}
array<uint64_t,1024> dk;
uint64_t deck6(int m){uint64_t s=0;for(int p=0;p<6;p++)s+=dk[del(m,6,p)];return s%big;}
array<int,6> labels(int m){
    array<int,6> d{};
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)if(arc(m,i,j)){d[i]+=8;d[j]++;}
    return d;
}
uint32_t encode(array<int,6> p){uint32_t s=0;for(int i=5;i>=0;i--)s=6*s+p[i];return s;}
bool findIso(int m,int w,uint32_t &cert){
   array<int,6> p{0,1,2,3,4,5},q{};
   auto a=labels(m),b=labels(w);
   do {
      bool yes=true;
      for(int i=0;i<6;i++)if (a[i]!=b[p[i]]){yes=false;break;}
      if(!yes)continue;
      for(int i=0;i<6 && yes;i++)for(int j=0;j<6;++j)if(arc(m,i,j)!=arc(w,p[i],p[j])){yes=false;break;}
      if(!yes)continue;
      for(int i=0;i<6;i++)q[p[i]]=i;
      cert=encode(p)|(encode(q)<<16);
      return true;
   }while(next_permutation(p.begin(),p.end()));
   return false;
}
int main(int argc,char **argv){
   if(argc!=2){cerr<<"usage: dag-six-generate OUTPUT_DATA_FILE"<<endl;return 2;}
   int k5[1024]; for(int m=0;m<1024;m++)k5[m]=deck5(m);
   for(int seed=1234567;seed<1234600;seed++){
      for(int i=0;i<1024;i++)dk[i]=score(k5[i],seed);
      map<uint64_t,int> rep;
      vector<uint32_t> witness(32768);
      bool ok=true;
      for(int m=0;m<32768;m++){
         auto k=deck6(m); int r=rep.try_emplace(k,m).first->second;
         if (!findIso(m,r,witness[m])){ok=false;cerr<<"collision "<<seed<<" "<<m<<" "<<r<<endl;break;}
      }
      if(!ok)continue;
      cout<<"seed "<<seed<<", distinct fingerprints "<<rep.size()<<endl;
      ofstream f(argv[1]);
      if(!f){cerr<<"could not write certificate data"<<endl;return 2;}
      f<<seed<<'\n';
      for(auto t : dk)f<<t<<' ';f<<'\n';
      for(auto t : witness)f<<t<<' ';f<<'\n';
      for(auto [k,m]:rep)f<<k<<' '<<m<<'\n';
      return 0;
   }
   return 1;
}
