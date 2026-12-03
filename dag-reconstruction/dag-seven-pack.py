"""Pack full order-seven proposed certificates for independent Lean replay."""
import argparse
import array
import pathlib
import struct
import sys
from collections import defaultdict

N=1<<21
S=1<<15
B=14
BUCKETS=1<<B
KEY_WIDTH=72
PAGE=32   # one Lean match per page of words
WORD=64   # witnesses per packed Nat
OUTER=128 # 16384 masks per witness page-group

def bit(i,j):
    return j*(j-1)//2+i

def swap_masks(i):
    keep=N-1
    ia=ib=oa=ob=0
    for j in range(i):
        ia|=1<<bit(j,i)
        ib|=1<<bit(j,i+1)
    for j in range(i+2,7):
        oa|=1<<bit(i,j)
        ob|=1<<bit(i+1,j)
    keep^=ia|ib|oa|ob
    return (bit(i,i+1),keep,ia,ib,oa,ob)

SWAPS=[swap_masks(i) for i in range(6)]
def minimum(m):
    for i,(adj,k,ia,ib,oa,ob) in enumerate(SWAPS):
        if not (m>>adj)&1:
            w=(m&k)|((m&ia)<<i)|((m&ib)>>i)|((m&oa)<<1)|((m&ob)>>1)
            if w<m:
                return False
    return True

def inverse_for(p):
    f=[]
    while len(f)<7:
        f.append(p%7)
        p//=7
    assert sorted(f)==list(range(7))
    return sum(f.index(j)*7**j for j in range(7))

def packwords(xs,width,word):
    for lo in range(0,len(xs),word):
        yield sum(x<<(width*i) for i,x in enumerate(xs[lo:lo+word]))

class Emitter:
    def __init__(self,out):
        self.out=out
    def write(self,name,data):
        path=self.out/(name+'.lean')
        if not path.exists() or path.read_text()!=data:
            path.write_text(data)
    def table(self,mod,name,words,page=PAGE):
        words=list(words)
        pages=[]
        for i in range(0,len(words),page):
            part=words[i:i+page]
            p=len(pages)
            sub=f"{mod}Data{p:03}"
            pages.append(sub)
            lines=[f"namespace DagSeven\n\ndef {name}{p:03} : Nat → Nat"]
            lines += [f"  | {j} => 0x{v:x}" for j,v in enumerate(part) if v]
            lines += ["  | _ => 0\n\nend DagSeven\n"]
            self.write(sub,"\n".join(lines))
        s=''.join('import '+p+'\n' for p in pages)+'\nnamespace DagSeven\n'
        s+=f'\ndef {name} (j : Nat) : Nat :=\n  let i := j%{page}\n  match j/{page} with\n'
        s+=''.join(f'  | {i} => {name}{i:03} i\n' for i in range(len(pages)))
        self.write(mod,s+'  | _ => 0\n\nend DagSeven\n')
    def aggregate(self,mod,base,name,gsize,groups):
        s=''.join(f'import {base}{i:03}\n' for i in groups)+'\nnamespace DagSeven\n'
        s+=f'\ndef {name} (k : Nat) : Nat :=\n  let i := k%{gsize}\n  match k/{gsize} with\n'
        s+=''.join(f'  | {i} => {name}{i:03} i\n' for i in groups)
        self.write(mod,s+'  | _ => 0\n\nend DagSeven\n')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("data",type=pathlib.Path)
    p.add_argument("output",type=pathlib.Path)
    p.add_argument("--group",type=int,action="append",default=[])
    args=p.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    e=Emitter(args.output)
    raw=args.data.read_bytes()
    assert raw[:8]==b"DAG7CERT"
    nr,=struct.unpack_from("<I",raw,8)
    ts=struct.unpack_from("<"+"Q"*S,raw,12)
    start_rep=12+8*S+4*N
    ws=array.array("I",raw[12+8*S:start_rep])
    if sys.byteorder!="little": ws.byteswap()
    assert len(ws)==N
    bk=defaultdict(list)
    for k,r in struct.iter_unpack("<QI",raw[start_rep:]):
        bk[k%BUCKETS].append(((k//BUCKETS+1)<<21)|r)
    assert sum(map(len,bk.values()))==nr
    d={}; codes=[0]; symbols=array.array("H",[0])*N
    count=0
    for m in range(N):
        if minimum(m):
            count+=1
            q=ws[m]
            if q not in d:
                d[q]=len(codes)
                codes.append(q|(inverse_for(q)<<20))
            symbols[m]=d[q]
    assert len(codes)<4096
    symbol_bits=max(1,(len(codes)-1).bit_length())
    e.table("DagSevenFullTagWords","fullTagWord",packwords(ts,64,32))
    e.table("DagSevenFullBuckets","fullBucket",[
        sum(t<<(KEY_WIDTH*j) for j,t in enumerate(bk[k])) for k in range(BUCKETS)],page=128)
    e.table("DagSevenFullPermutations","fullPermWord",packwords(codes,40,32))
    groups=sorted(set(args.group)) if args.group else list(range(OUTER))
    assert all(0<=g<OUTER for g in groups)
    for g in groups:
        ws0=g*(N//OUTER)
        ws1=ws0+N//OUTER
        e.table(f"DagSevenFullWitnessGroup{g:03}",f"fullWitnessWord{g:03}",
            packwords(symbols[ws0:ws1],symbol_bits,WORD))
    e.aggregate("DagSevenFullWitnesses","DagSevenFullWitnessGroup","fullWitnessWord",(N//OUTER)//WORD,groups)
    e.write("DagSevenFullTagCore",'''import DagSevenFullTagWords
import DagSevenCertificateCore

namespace DagSeven

def fullTag (m : DagSix.Mask) : Nat :=
  DagSix.slot (fullTagWord (m.val/32)) 64 (m.val%32)

end DagSeven
''')
    e.write("DagSevenFullData",f'''import DagSevenFullTagCore
import DagSevenFullBuckets
import DagSevenFullPermutations
import DagSevenFullWitnesses

namespace DagSeven

def fullWitness (m : Nat) : Nat :=
  let j := DagSix.slot (fullWitnessWord (m/64)) {symbol_bits} (m%64)
  DagSix.slot (fullPermWord (j/32)) 40 (j%32)

def fullFuel : Nat := {max(map(len,bk.values()))}

end DagSeven
''')
    print(f"{count} local minima; {len(codes)-1} permutation symbols; {len(groups)} witness groups; max bucket {max(map(len,bk.values()))}")

if __name__=="__main__":
    main()
