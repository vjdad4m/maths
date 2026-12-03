"""Generate bounded kernel checks for all masks, verifying only local minima."""
from pathlib import Path
import argparse

P=2048
Q=16
STEP=64

def put(dst,name,s):
    (dst/(name+'.lean')).write_text(s)

def generate(dst,begin,end,final):
    dst.mkdir(parents=True,exist_ok=True)
    put(dst,'DagSevenReplayIndex','''import DagSevenFullData
import DagSevenFastMinimum

open DagPathSquare
namespace DagSeven

def ReplayValid (m : Mask) : Prop :=
  ¬IsFastMinimum m ∨ Valid fullTag fullBucket fullWitness fullFuel m

instance (m : Mask) : Decidable (ReplayValid m) := by unfold ReplayValid; infer_instance

def replayIndex (b : Fin 2048) (i : Fin 1024) : Mask :=
  ⟨1024*b.val+i.val,by have := b.isLt; have := i.isLt; omega⟩

def replaySlot (q : Fin 16) (i : Fin 64) : Fin 1024 :=
  ⟨64*q.val+i.val,by have := q.isLt; have := i.isLt; omega⟩

theorem replaySlot_exhaustive (P : Fin 1024→Prop)
    (h : ∀ q : Fin 16,∀ i : Fin 64,P (replaySlot q i)) (m : Fin 1024) : P m := by
  let q : Fin 16 := ⟨m.val/64,by have := m.isLt; omega⟩
  let i : Fin 64 := ⟨m.val%64,Nat.mod_lt _ (by decide)⟩
  have eq : replaySlot q i=m := by
    apply Fin.ext
    change 64*(m.val/64)+m.val%64=m.val
    omega
  rw [←eq]; exact h q i

end DagSeven
''')
    for b in range(begin,end):
        s='''import DagSevenReplayIndex

namespace DagSeven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

'''
        for q in range(Q):
            s+=f'''theorem replay_{b:04}_{q:02} : ∀ i : Fin {STEP},
    ReplayValid (replayIndex {b} (replaySlot {q} i)) := by decide +kernel

'''
        s+=f'''theorem replay_block_{b:04} : ∀ i : Fin 1024,ReplayValid (replayIndex {b} i) := by
  apply replaySlot_exhaustive
  intro q i
  fin_cases q
'''
        s+=''.join(f'  · exact replay_{b:04}_{q:02} i\n' for q in range(Q))
        put(dst,f'DagSevenReplayBlock{b:04}',s+'\nend DagSeven\n')
    if not final: return
    for g in range(128):
        names=list(range(16*g,16*(g+1)))
        s=''.join(f'import DagSevenReplayBlock{b:04}\n' for b in names)
        s+=f'''
namespace DagSeven

theorem replay_group_{g:03} (j : Fin 16) (i : Fin 1024) :
    ReplayValid (replayIndex ⟨{16*g}+j.val,by have := j.isLt; omega⟩ i) := by
  fin_cases j
'''
        s+=''.join(f'  · exact replay_block_{b:04} i\n' for b in names)
        put(dst,f'DagSevenReplayGroup{g:03}',s+'\nend DagSeven\n')
    for k in range(8):
        names=list(range(16*k,16*(k+1)))
        s=''.join(f'import DagSevenReplayGroup{g:03}\n' for g in names)
        s+=f'''
namespace DagSeven

theorem replay_outer_{k:02} (g : Fin 16) (j : Fin 16) (i : Fin 1024) :
    ReplayValid (replayIndex ⟨{256*k}+16*g.val+j.val,by have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases g
'''
        s+=''.join(f'  · exact replay_group_{g:03} j i\n' for g in names)
        put(dst,f'DagSevenReplayOuter{k:02}',s+'\nend DagSeven\n')
    s=''.join(f'import DagSevenReplayOuter{k:02}\n' for k in range(8))
    s+='''
namespace DagSeven

theorem replay_outer_all (k : Fin 8) (g : Fin 16) (j : Fin 16) (i : Fin 1024) :
    ReplayValid (replayIndex ⟨256*k.val+16*g.val+j.val,by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
'''
    s+=''.join(f'  · exact replay_outer_{k:02} g j i\n' for k in range(8))
    s+='''
theorem replay_all (m : Mask) : ReplayValid m := by
  let k : Fin 8 := ⟨m.val/262144,by have := m.isLt; change m.val<2097152 at this; omega⟩
  let g : Fin 16 := ⟨(m.val%262144)/16384,by omega⟩
  let j : Fin 16 := ⟨(m.val%16384)/1024,by omega⟩
  let i : Fin 1024 := ⟨m.val%1024,Nat.mod_lt _ (by decide)⟩
  have eq : replayIndex ⟨256*k.val+16*g.val+j.val,by have := k.isLt; have := g.isLt; have := j.isLt; omega⟩ i=m := by
    apply Fin.ext
    change 1024*(256*(m.val/262144)+16*((m.val%262144)/16384)+(m.val%16384)/1024)+m.val%1024=m.val
    omega
  rw [←eq]; exact replay_outer_all k g j i

#print axioms replay_all
end DagSeven
'''
    put(dst,'DagSevenReplayAll',s)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    p.add_argument("--begin",type=int,default=0)
    p.add_argument("--end",type=int,default=P)
    p.add_argument("--final",action="store_true")
    args=p.parse_args()
    generate(args.out,args.begin,args.end,args.final)
