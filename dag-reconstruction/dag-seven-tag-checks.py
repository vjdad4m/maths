"""Generate kernel checks for the 32,768 cached six-card tags."""
from pathlib import Path
import argparse

P=512
G=16

def put(dst,name,s):
    (dst/(name+'.lean')).write_text(s)

def generate(dst):
    dst.mkdir(parents=True,exist_ok=True)
    put(dst,'DagSevenFullTagCheckIndex','''import DagSevenFullTagCore

namespace DagSeven
set_option linter.unusedSimpArgs false

def tagIndex (b : Fin 512) (i : Fin 64) : DagSix.Mask :=
  ⟨64*b.val+i.val,by have := b.isLt; have := i.isLt; omega⟩

def tagQuarter (q : Fin 4) (i : Fin 16) : Fin 64 :=
  ⟨16*q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩

theorem tagQuarter_exhaustive (P : Fin 64→Prop)
    (h : ∀ q : Fin 4,∀ i : Fin 16,P (tagQuarter q i)) (m : Fin 64) : P m := by
  let q : Fin 4 := ⟨m.val/16,by have := m.isLt; omega⟩
  let i : Fin 16 := ⟨m.val%16,Nat.mod_lt _ (by decide)⟩
  have eq : tagQuarter q i=m := by
    apply Fin.ext
    change 16*(m.val/16)+m.val%16=m.val
    omega
  rw [←eq]; exact h q i

end DagSeven
''')
    for b in range(P):
        name=f'DagSevenTagCheck{b:03}'
        s='''import DagSevenFullTagCheckIndex

namespace DagSeven
set_option maxHeartbeats 0
set_option maxRecDepth 100000

'''
        for q in range(4):
            s+=f'''theorem tag_check_{b:03}_{q} : ∀ i : Fin 16,
    fullTag (tagIndex {b} (tagQuarter {q} i))=tagAt (tagIndex {b} (tagQuarter {q} i)) := by
  decide +kernel

'''
        s+=f'''theorem tag_check_{b:03} : ∀ i : Fin 64,fullTag (tagIndex {b} i)=tagAt (tagIndex {b} i) := by
  apply tagQuarter_exhaustive
  intro q i
  fin_cases q
'''
        s+=''.join(f'  · exact tag_check_{b:03}_{q} i\n' for q in range(4))
        s+='\nend DagSeven\n'
        put(dst,name,s)
    for k in range(P//G):
        s=''.join(f'import DagSevenTagCheck{b:03}\n' for b in range(k*G,(k+1)*G))
        s+=f'''
namespace DagSeven

theorem tag_group_{k:02} (j : Fin 16) (i : Fin 64) :
    fullTag (tagIndex ⟨{16*k}+j.val,by have := j.isLt; omega⟩ i)=
      tagAt (tagIndex ⟨{16*k}+j.val,by have := j.isLt; omega⟩ i) := by
  fin_cases j
'''
        s+=''.join(f'  · exact tag_check_{b:03} i\n' for b in range(k*G,(k+1)*G))
        put(dst,f'DagSevenTagGroup{k:02}',s+'\nend DagSeven\n')
    s=''.join(f'import DagSevenTagGroup{k:02}\n' for k in range(P//G))
    s+='''
namespace DagSeven

theorem all_tag_groups (k : Fin 32) (j : Fin 16) (i : Fin 64) :
    fullTag (tagIndex ⟨16*k.val+j.val,by have := k.isLt; have := j.isLt; omega⟩ i)=
      tagAt (tagIndex ⟨16*k.val+j.val,by have := k.isLt; have := j.isLt; omega⟩ i) := by
  fin_cases k
'''
    s+=''.join(f'  · exact tag_group_{k:02} j i\n' for k in range(P//G))
    s+='''
theorem full_tag_sound (m : DagSix.Mask) : fullTag m=tagAt m := by
  let k : Fin 32 := ⟨m.val/1024,by have := m.isLt; change m.val<32768 at this; omega⟩
  let j : Fin 16 := ⟨(m.val%1024)/64,by omega⟩
  let i : Fin 64 := ⟨m.val%64, Nat.mod_lt _ (by decide)⟩
  have eq : tagIndex ⟨16*k.val+j.val,by have := k.isLt; have := j.isLt; omega⟩ i=m := by
    apply Fin.ext
    change 64*(16*(m.val/1024)+(m.val%1024)/64)+m.val%64=m.val
    omega
  rw [←eq]; exact all_tag_groups k j i

#print axioms full_tag_sound
end DagSeven
'''
    put(dst,'DagSevenFullTagSound',s)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path)
    generate(p.parse_args().out)
