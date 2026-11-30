import CardinalitySevenUpperLP
import Mathlib.Data.Finset.SymmDiff

namespace UnionClosedBoundary.FiniteMask
open Finset
open scoped symmDiff
set_option maxRecDepth 25000
set_option maxHeartbeats 7000000

/-- The family attaining the minimum possible score for a marked optional point:
keep every footprint avoiding it and the mandatory top footprints. -/
def sevenDeepBasis (i : Fin 6) : Finset ℕ :=
  (range 64).filter (fun a => a.testBit i.val=false ∨ a∈sevenUpperKnown)

private theorem sevenDeep_basis_score : ∀ i : Fin 6, (∑ a∈sevenDeepBasis i,sevenUpperScore i.val a) = -211 := by
  decide +kernel

private theorem sevenDeep_add_cost : ∀ (i : Fin 6) (a : Fin 64), a.val∉sevenDeepBasis i →
    (6:ℤ)≤sevenUpperScore i.val a.val := by decide +kernel

private theorem sevenDeep_remove_cost : ∀ (i : Fin 6) (a : Fin 64), a.val∈sevenDeepBasis i → a.val∉sevenUpperKnown →
    sevenUpperScore i.val a.val≤ -6 := by decide +kernel

private theorem sevenDeep_sum_extend (S : Finset ℕ) (lim : ∀ a∈S,a<64) (w : ℕ→ℤ) :
    (∑ a∈range 64, if a∈S then w a else 0) = ∑ a∈S,w a := by
  classical
  rw [←sum_filter]
  have filt : (range 64).filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun u => ⟨lim a u,u⟩⟩
  rw [filt]

/-- Deviating from the extremal footprint family costs at least six
score units for each membership bit changed. -/
theorem sevenDeep_deficit_cost (i : Fin 6) (S : Finset ℕ) (lim : ∀ a∈S,a<64)
    (known : ∀ a∈sevenUpperKnown, a∈S) :
    (6:ℤ)*((S ∆ sevenDeepBasis i).card:ℤ) ≤ (∑ a∈S,sevenUpperScore i.val a)+211 := by
  classical
  let D := S ∆ sevenDeepBasis i
  let w := sevenUpperScore i.val
  have bl (a : ℕ) (h : a∈sevenDeepBasis i) : a<64 := mem_range.mp (mem_filter.mp h).1
  have dl (a : ℕ) (h : a∈D) : a<64 :=
    (mem_symmDiff.mp h).elim (fun z => lim _ z.1) (fun z => bl _ z.1)
  have term (a : ℕ) (ha : a∈range 64) :
      (if a∈D then (6:ℤ) else 0) ≤ (if a∈S then w a else 0) -
        (if a∈sevenDeepBasis i then w a else 0) := by
    have raw := mem_range.mp ha
    by_cases aS : a∈S <;> by_cases aB : a∈sevenDeepBasis i
    · simp [D,mem_symmDiff,aS,aB]
    · have c : (6:ℤ)≤w a := sevenDeep_add_cost i ⟨a,raw⟩ aB
      simpa [D,mem_symmDiff,aS,aB] using c
    · have kn : a∉sevenUpperKnown := fun e => aS (known a e)
      have c : w a≤ -6 := sevenDeep_remove_cost i ⟨a,raw⟩ aB kn
      have d : (6:ℤ)≤ -w a := by omega
      simpa [D,mem_symmDiff,aS,aB] using d
    · simp [D,mem_symmDiff,aS,aB]
  have q := sum_le_sum term
  rw [sum_sub_distrib,sevenDeep_sum_extend D dl,sevenDeep_sum_extend S lim,
    sevenDeep_sum_extend (sevenDeepBasis i) bl] at q
  change (∑ _∈D,(6:ℤ)) ≤ (∑ a∈S,sevenUpperScore i.val a) -
    (∑ a∈sevenDeepBasis i,sevenUpperScore i.val a) at q
  rw [sevenDeep_basis_score i,sum_const,nsmul_eq_mul,mul_comm] at q
  simpa only [sub_neg_eq_add] using q

theorem sevenDeep_lower (i : Fin 6) (S : Finset ℕ) (lim : ∀ a∈S,a<64) (known : ∀ a∈sevenUpperKnown, a∈S) :
    (-211:ℤ)≤∑ a∈S,sevenUpperScore i.val a := by
  have q := sevenDeep_deficit_cost i S lim known
  have non : (0:ℤ)≤((S ∆ sevenDeepBasis i).card:ℤ) := by positivity
  omega

theorem sevenDeep_extreme_unique (i : Fin 6) (S : Finset ℕ)
    (lim : ∀ a∈S,a<64) (known : ∀ a∈sevenUpperKnown,a∈S)
    (deep : (∑ a∈S,sevenUpperScore i.val a)≤ -211) :
    S=sevenDeepBasis i := by
  have q := sevenDeep_deficit_cost i S lim known
  have zero : (S ∆ sevenDeepBasis i).card=0 := by omega
  exact symmDiff_eq_empty.mp (card_eq_zero.mp zero)

theorem sevenDeep_basis_total : ∀ i : Fin 6,
    (∑ j∈range 6,∑ a∈sevenDeepBasis i,sevenUpperScore j a) = -11 := by
  decide +kernel

def sevenDeepToggle (i : Fin 6) (a : Fin 65) : Finset ℕ :=
  if a.val<64 then sevenDeepBasis i ∆ {a.val} else sevenDeepBasis i

/-- Close to the sharp −211 bound, at most one footprint can differ
from the extremal family attaining that bound. -/
theorem sevenDeep_toggle_cover (i : Fin 6) (S : Finset ℕ)
    (lim : ∀ a∈S,a<64) (known : ∀ a∈sevenUpperKnown,a∈S)
    (deep : (∑ a∈S,sevenUpperScore i.val a)≤ -200) :
    ∃ a : Fin 65, S=sevenDeepToggle i a := by
  let D := S ∆ sevenDeepBasis i
  have bnd : (6:ℤ)*(D.card:ℤ) ≤ (∑ a∈S,sevenUpperScore i.val a)+211 :=
    sevenDeep_deficit_cost i S lim known
  have recover : S=sevenDeepBasis i ∆ D := by
    ext a
    by_cases aS : a∈S <;> by_cases aB : a∈sevenDeepBasis i <;> simp [D,mem_symmDiff,aS,aB]
  rcases (show D.card=0∨D.card=1 by omega) with zero|one
  · refine ⟨64,?_⟩
    have q : S=sevenDeepBasis i := symmDiff_eq_empty.mp (card_eq_zero.mp zero)
    exact q.trans (by rfl)
  · obtain ⟨a,eq⟩ := card_eq_one.mp one
    have z : a∈D := eq.symm ▸ (by simp)
    have aL : a<64 := by
      rcases (mem_symmDiff.mp z) with p|p
      · exact lim a p.1
      · exact mem_range.mp (mem_filter.mp p.1).1
    refine ⟨⟨a,by omega⟩,?_⟩
    rw [recover,eq]
    exact (if_pos aL).symm

#print axioms sevenDeep_toggle_cover
#print axioms sevenDeep_lower
#print axioms sevenDeep_extreme_unique
#print axioms sevenDeep_basis_total
end UnionClosedBoundary.FiniteMask
