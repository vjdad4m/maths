from fractions import Fraction
from functools import reduce
from math import lcm
from scipy.optimize import linprog
from itertools import combinations
from pathlib import Path
import numpy as np

spec=[]
def row(items,rhs,lean):
 spec.append((dict(items),rhs,lean))
for a,b in combinations(range(32),2):
 u=a|b
 if u not in (a,b):
  row(((a,1),(b,1),(u,-1)),1,f'huc {a} {b} (by decide) (by decide)')
for a in range(32):
 for j,t in enumerate((7,25)):
  if a|t!=a:
   row(((a,1),(a|t,-1)),0,f'(stable {a} (by decide)).{j+1}')
for a in range(32):
 row(((a,-1),),0,f'v_nonneg {a}')
 row(((a,1),),1,f'v_le_one {a}')

def obj(a,kind):
 r=a.bit_count()
 return 2*r-5 if kind=='slope' else (2*r-5)*r-(5-r)

def branch(name,kind,mode,answer):
 rows=spec.copy()
 rows.append(({31:-1},-1,'top_ge'))
 if mode.startswith('noEmpty'):rows.append(({0:1},0,'empty_le'))
 if mode=='noEmpty0':rows.append(({2:1},0,'pivot_le'))
 if mode=='noEmpty1':rows.append(({2:-1},-1,'pivot_ge'))
 if mode=='coatoms':
  for a in range(31):
   if a.bit_count()==4:
    rows.append(({a:-1},-1,f'coatom_ge {a} (by decide) (by decide)'))
 matrix=np.asarray([[items.get(a,0) for a in range(32)] for items,_,_ in rows])
 rhs=np.asarray([r for _,r,_ in rows])
 objv=np.asarray([obj(a,kind) for a in range(32)])
 opt=linprog(objv,A_ub=matrix,b_ub=rhs,bounds=[(None,None)]*32,method='highs')
 assert opt.success
 rat=[Fraction(max(0,-w.item())).limit_denominator(10000) for w in opt.ineqlin.marginals]
 scale=lcm(*(s.denominator for s in rat))
 w=[int(s*scale) for s in rat]
 assert (np.asarray(w)@matrix==-scale*objv).all(),(name,opt.fun)
 bound=int(np.asarray(w)@rhs)
 assert -((bound)//scale)>=answer,(name,scale,bound,answer)
 facts=[(i,v,rows[i][2]) for i,v in enumerate(w) if v]
 expr='0'
 for a in reversed(range(32)):
  expr=f'(({int(objv[a])}:ℤ)*v {a} + {expr})'
 head=f'''theorem {name} (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1)'''
 if mode.startswith('noEmpty'):head+=' (empty : v 0=0)'
 if mode=='noEmpty0':head+=' (pivot : v 2=0)'
 if mode=='noEmpty1':head+=' (pivot : v 2=1)'
 if mode=='coatoms':head+='\n    (coatom : ∀ a, a<32 → overlapRank a=4 → v a=1)'
 val=f'overlap{"Slope" if kind=="slope" else "Offset"}'
 header=head+f' :\n    ({answer}:ℤ)≤overlapEval v {val} := by\n'
 out=[]
 all_lean=' '.join(c for _,_,c in facts)
 if 'v_nonneg' in all_lean:out.append('  have v_nonneg (a : ℕ) : 0≤v a := by rcases binary a with h|h <;> omega')
 if 'v_le_one' in all_lean:out.append('  have v_le_one (a : ℕ) : v a≤1 := by rcases binary a with h|h <;> omega')
 if 'top_ge' in all_lean:out.append('  have top_ge : -v 31≤-1 := by omega')
 if 'empty_le' in all_lean:out.append('  have empty_le : v 0≤0 := by omega')
 if 'pivot_le' in all_lean:out.append('  have pivot_le : v 2≤0 := by omega')
 if 'pivot_ge' in all_lean:out.append('  have pivot_ge : -v 2≤-1 := by omega')
 if 'coatom_ge' in all_lean:out.append('  have coatom_ge (a : ℕ) (b : a<32) (r : overlapRank a=4) : -v a≤-1 := by have e := coatom a b r; omega')
 # The explicit finite expression is definitionally equal to the mask-list sum.
 out.append(f'  change ({answer}:ℤ)≤{expr}')
 for i,m,c in facts:
  if c.startswith('huc ') or c.startswith('(stable '):
   terms='+'.join(f'({w}:ℤ)*v {a}' for a,w in rows[i][0].items())
   if c.startswith('huc '):
    u,a,b=sorted(rows[i][0],key=lambda z:rows[i][0][z])
    typ=f'v {a}+v {b}-v {u}≤1'
   else:
    u,a=sorted(rows[i][0],key=lambda z:rows[i][0][z])
    typ=f'v {a}≤v {u}'
   out.append(f'  have h{i} : {typ} := {c}')
  else:
   out.append(f'  have h{i} := {c}')
 # Use only exact integer arithmetic. The checked dual identity is the proof plan.
 lhs=f'(-{scale}:ℤ)*{expr}'
 out.append(f'  have bound : {lhs}≤({bound}:ℤ) := by')
 xs=', '.join(f'h{i}' for i,_,_ in facts)
 out.append(f'    linarith only [{xs}]')
 out.append('  omega')
 if '(stable ' not in all_lean:header=header.replace('(stable :','(_stable :')
 return header+'\n'.join(out)+'\n\n'

lead='''import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
set_option maxHeartbeats 15000000
set_option maxRecDepth 28000

def overlapRank (a : ℕ) : ℕ :=
    (if a.testBit 0 then 1 else 0) + (if a.testBit 1 then 1 else 0) +
    (if a.testBit 2 then 1 else 0) + (if a.testBit 3 then 1 else 0) +
    (if a.testBit 4 then 1 else 0)

def overlapSlope (a : ℕ) : ℤ := 2*(overlapRank a:ℤ)-5
def overlapOffset (a : ℕ) : ℤ := overlapSlope a*(overlapRank a:ℤ) - (5-(overlapRank a:ℤ))
def overlapEval (v : ℕ → ℤ) (w : ℕ → ℤ) : ℤ :=
  ((List.range 32).map fun a => w a*v a).sum

'''
targets=[('overlapSlope_all','slope','all',-4),('overlapOffset_all','offset','all',0),
         ('overlapSlope_no_empty','slope','noEmpty',0),('overlapOffset_no_empty','offset','noEmpty',5),
         ('overlapSlope_coatoms','slope','coatoms',0),('overlapOffset_coatoms','offset','coatoms',0),
         ('overlapSlope_no_empty_zero','slope','noEmpty0',1),('overlapSlope_no_empty_one','slope','noEmpty1',1)]
lean=lead
for case in targets:lean+=branch(*case)
lean+="""
/-- Without the empty pattern the union-closed stabilized family has a
strictly positive slope. Splitting one valuation coordinate suffices. -/
theorem overlapSlope_no_empty_strict (v : ℕ → ℤ)
    (binary : ∀ a, v a=0 ∨ v a=1)
    (huc : ∀ a b, a<32 → b<32 → v a+v b-v (a ||| b)≤1)
    (stable : ∀ a, a<32 → v a≤v (a ||| 7) ∧ v a≤v (a ||| 25))
    (top : v 31=1) (empty : v 0=0) : 1≤overlapEval v overlapSlope := by
  rcases binary 2 with h|h
  · exact overlapSlope_no_empty_zero v binary huc stable top empty h
  · exact overlapSlope_no_empty_one v binary huc stable top empty h

#print axioms overlapSlope_no_empty_strict
"""
lean+='\n'.join(f'#print axioms {name}' for name, *_ in targets)
lean+='\nend UnionClosedBoundary\n'
p=Path('CardinalityOverlapAffineProof.lean');t=p.with_suffix('.draft');t.write_text(lean);t.replace(p)
