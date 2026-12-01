from sympy import primerange,n_order
T=120
ps=[(int(p),int(n_order(10,p))) for p in primerange(3,4000) if p!=5 and T%int(n_order(10,p))==0]
mask=lambda p: sum(2**i for i in {x*x%p for x in range(p)})
rows=[(p,o,mask(p)) for p,o in ps]
good=[(a,b) for a in range(T) for b in range(T) if all((m>>((100*(pow(10,a,p)+pow(10,b,p))+16)%p))&1 for p,o,m in rows)]
preamble='''import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq

namespace SquareSuffix16Sieve

set_option maxHeartbeats 0
set_option maxRecDepth 40000

private def Check (p per mask a b : Nat) : Bool :=
  mask.testBit ((100*(10^(a%per)+10^(b%per))+16)%p)

private theorem powerPeriod {p per : Nat} (h : Nat.ModEq p (10^per) 1) (a : Nat) :
    Nat.ModEq p (10^a) (10^(a%per)) := by
  have hh : Nat.ModEq p ((10^per)^(a/per)) (1^(a/per)) := h.pow _
  have hx := (Nat.ModEq.refl ((10:Nat)^(a%per))).mul hh
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hx
  exact hx

private theorem checkOne {p per mask N n a b : Nat} (hp : 0 < p) (hper : per ∣ N)
    (h10 : Nat.ModEq p (10^per) 1)
    (hbits : ∀ i : Fin p, mask.testBit (i.val^2%p) = true)
    (h : n^2 = 100*(10^a+10^b)+16) : Check p per mask (a%N) (b%N) = true := by
  have ha := powerPeriod h10 a
  have hb := powerPeriod h10 b
  have hf := ((Nat.ModEq.refl 100).mul (ha.add hb)).add (Nat.ModEq.refl 16)
  have hn : Nat.ModEq p (n%p) n := by simp [Nat.ModEq]
  have hq := (hn.pow 2).trans (h ▸ hf)
  unfold Check
  rw [Nat.mod_mod_of_dvd _ hper, Nat.mod_mod_of_dvd _ hper, ← hq]
  exact hbits ⟨n%p, Nat.mod_lt _ hp⟩
'''
preamble=preamble.replace('  have hq := (hn.pow 2).trans (h ▸ hf)','  have hq : Nat.ModEq p ((n%p)^2) (100*(10^(a%per)+10^(b%per))+16) := by\n    apply (hn.pow 2).trans\n    rw [h]\n    exact hf')
preamble=preamble.replace('  unfold Check','  change (n%p)^2%p = (100*(10^(a%per)+10^(b%per))+16)%p at hq\n  unfold Check')
defs='\nprivate def passes (a b : Nat) : Bool :=\n  '+' &&\n  '.join(f'Check {p} {o} {m} a b' for p,o,m in rows)+'\n'
defs+='\nprivate def survivor (a b : Nat) : Bool :=\n  '+str(good)+'.contains (a,b)\n'
lemma=f'''
private theorem necessary {{n a b : Nat}}
    (h : n^2 = 100*(10^a+10^b)+16) : passes (a%{T}) (b%{T}) = true := by
  unfold passes
'''
for p,o,m in rows:
 lemma+=f'  have h{p} : Check {p} {o} {m} (a%{T}) (b%{T}) = true :=\n    checkOne (n := n) (by decide) (by decide) (by decide) (by decide) h\n'
lemma+='  simp only ['+', '.join('h'+str(p) for p,o,m in rows)+', Bool.and_self]\n'
lemma+='\n'
for i in range(T):
 lemma+=f'private theorem row{i:03} : ∀ b : Fin {T}, passes {i} b.val = true → survivor {i} b.val = true := by decide\n'
lemma+=f'\nprivate theorem grid (a b : Fin {T}) : passes a.val b.val = true → survivor a.val b.val = true := by\n'
lemma+='  fin_cases a\n'+''.join(f'  · exact row{i:03} b\n' for i in range(T))
lemma+=f'''
/-- Necessary exponent residue-pair list. -/
theorem exponent_pair {{n a b : Nat}}
    (h : n^2 = 100*(10^a+10^b)+16) :
    {good}.contains (a%{T}, b%{T}) = true :=
  grid ⟨a%{T}, Nat.mod_lt _ (by decide)⟩ ⟨b%{T}, Nat.mod_lt _ (by decide)⟩ (necessary h)

#print axioms exponent_pair
end SquareSuffix16Sieve
'''
open('SquareSuffixSieve.lean','w').write(preamble+defs+lemma)
print(rows,good)
