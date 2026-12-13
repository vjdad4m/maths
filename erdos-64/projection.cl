__kernel void branch(__constant const uint* N, __global uint* out, uint start, uint n) {
 uint x=start | (uint)get_global_id(0);
 if(!x || !(x&(x-1u)) || (x&((x<<1)|(x>>(n-1u)))))return;
 uint odd=0;
 for(uint z=x; z; z&=z-1u){
   uint v=31u-clz(z&-z);
   if(N[v]&x)return;
   odd^=N[v];
 }
 if(popcount(odd)>3)return;
 uint candidates=x;
 for(uint z=odd;z;z&=z-1u)candidates&=N[31u-clz(z&-z)];
 if(!candidates)return;
 atomic_inc(out);
 atomic_min(out+1,x);
 if(popcount(odd)<=1){atomic_inc(out+2);atomic_min(out+3,x);}
}
