"""Generate small reflected checker shards for seven-vertex DAGs."""
import argparse
import array
import importlib.util
import pathlib
import struct
import sys

here=pathlib.Path(__file__).parent
def load(name,b):
    s=importlib.util.spec_from_file_location(name,here/b)
    m=importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m
d=load("dag_pack","dag-seven-pack.py")
p=load("dag_pilot","dag-seven-preview.py")
N=1<<21
S=1<<15
WORD=16
STEP=32
BLOCK=256
WIDTH=61
NB=N//BLOCK

def write(path,s):
    if not path.exists() or path.read_text()!=s:
        path.write_text(s)

def run(args):
    raw=args.data.read_bytes()
    assert raw[:8]==b"DAG7CERT"
    nr,=struct.unpack_from("<I",raw,8)
    tags=struct.unpack_from("<"+"Q"*S,raw,12)
    start_rep=12+8*S+4*N
    ws=array.array("I",raw[12+8*S:start_rep])
    if sys.byteorder!="little": ws.byteswap()
    reps=dict(struct.iter_unpack("<QI",raw[start_rep:]))
    assert len(reps)==nr and len(ws)==N
    args.output.mkdir(parents=True,exist_ok=True)
    write(args.output/"DagSevenForcedIndex.lean",'''import DagSevenFullTagCore
import DagSevenFullBuckets
import DagSevenForcedReplay

open DagPathSquare
namespace DagSeven

def forcedIndex (b : Fin 8192) (i : Fin 256) : Mask :=
  ⟨256*b.val+i.val,by have := b.isLt; have := i.isLt; omega⟩

def forcedSlot (q : Fin 8) (i : Fin 32) : Fin 256 :=
  ⟨32*q.val+i.val,by have := q.isLt; have := i.isLt; omega⟩

def ForcedWitness (m : Mask) : Prop :=
  ∃ data : Nat,verifyFactored fullTag fullBucket 32 data m=true

theorem forcedSlot_exhaustive (P : Fin 256→Prop)
    (h : ∀ q : Fin 8,∀ i : Fin 32,P (forcedSlot q i)) (m : Fin 256) : P m := by
  let q : Fin 8 := ⟨m.val/32,by have := m.isLt; omega⟩
  let i : Fin 32 := ⟨m.val%32,Nat.mod_lt _ (by decide)⟩
  have eq : forcedSlot q i=m := by
    apply Fin.ext
    change 32*(m.val/32)+m.val%32=m.val
    omega
  rw [←eq]; exact h q i

end DagSeven
''')
    for b in range(args.begin,args.end):
        vals=[]
        for m in range(b*BLOCK,(b+1)*BLOCK):
            if d.minimum(m):
                k=sum(tags[p.deleted(m,j)] for j in range(7)) & p.MASK
                r=reps[k]
                w=ws[m]|(p.inverse_for(ws[m])<<20)
                vals.append(r|(w<<21))
            else:
                vals.append(0)
        s=f'''import DagSevenForcedIndex

namespace DagSeven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def forcedData_{b:04} : Nat→Nat
'''
        s+=''.join(f'  | {j} => 0x{v:x}\n' for j,v in enumerate(d.packwords(vals,WIDTH,WORD)) if v)
        s+='  | _ => 0\n\n'
        s+=f'''def forcedAt_{b:04} (i : Fin 256) : Nat :=
  DagSix.slot (forcedData_{b:04} (i.val/{WORD})) {WIDTH} (i.val%{WORD})

'''
        for q in range(8):
            s+=f'''theorem forced_replay_{b:04}_{q:02} : ∀ i : Fin 32,
    verifyFactored fullTag fullBucket 32 (forcedAt_{b:04} (forcedSlot {q} i))
      (forcedIndex {b} (forcedSlot {q} i))=true := by decide +kernel

'''
        s+=f'''theorem forced_block_{b:04} : ∀ i : Fin 256,
    ForcedWitness (forcedIndex {b} i) := by
  apply forcedSlot_exhaustive
  intro q i
  fin_cases q
'''
        s+=''.join(f'  · exact ⟨_,forced_replay_{b:04}_{q:02} i⟩\n' for q in range(8))
        s+='\nend DagSeven\n'
        write(args.output/f'DagSevenForcedBlock{b:04}.lean',s)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("data",type=pathlib.Path)
    a.add_argument("output",type=pathlib.Path)
    a.add_argument("--begin",type=int,default=0)
    a.add_argument("--end",type=int,default=NB)
    args=a.parse_args()
    assert 0<=args.begin<=args.end<=NB
    run(args)
