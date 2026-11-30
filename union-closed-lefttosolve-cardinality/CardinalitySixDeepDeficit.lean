import CardinalitySixUpperLP
import Mathlib.Data.Finset.SymmDiff

namespace UnionClosedBoundary.FiniteMask
open Finset
open scoped symmDiff
set_option maxRecDepth 25000
set_option maxHeartbeats 7000000

/-- The family attaining the minimum possible score for optional point 4:
keep every footprint avoiding it and the mandatory top footprints. -/
def sixDeepBasis : Finset ℕ :=
  (range 32).filter (fun a => a<16 ∨ a∈sixUpperKnown)

private theorem sixDeep_basis_score : (∑ a∈sixDeepBasis,sixUpperScore 4 a) = -93 := by
  decide +kernel

private theorem sixDeep_add_cost : ∀ a : Fin 32, a.val∉sixDeepBasis →
    (7:ℤ)≤sixUpperScore 4 a.val := by decide +kernel

private theorem sixDeep_remove_cost : ∀ a : Fin 32, a.val∈sixDeepBasis → a.val∉sixUpperKnown →
    sixUpperScore 4 a.val≤ -7 := by decide +kernel

private theorem sixDeep_sum_extend (S : Finset ℕ) (lim : ∀ a∈S,a<32) (w : ℕ→ℤ) :
    (∑ a∈range 32, if a∈S then w a else 0) = ∑ a∈S,w a := by
  classical
  rw [←sum_filter]
  have filt : (range 32).filter (fun a => a∈S)=S := by
    ext a
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun u => ⟨lim a u,u⟩⟩
  rw [filt]

/-- Deviating from the extremal footprint family costs at least seven
score units for each membership bit changed. -/
theorem sixDeep_deficit_cost (S : Finset ℕ) (lim : ∀ a∈S,a<32)
    (known : ∀ a∈sixUpperKnown, a∈S) :
    (7:ℤ)*((S ∆ sixDeepBasis).card:ℤ) ≤ (∑ a∈S,sixUpperScore 4 a)+93 := by
  classical
  let D := S ∆ sixDeepBasis
  let w := sixUpperScore 4
  have bl (a : ℕ) (h : a∈sixDeepBasis) : a<32 := mem_range.mp (mem_filter.mp h).1
  have dl (a : ℕ) (h : a∈D) : a<32 :=
    (mem_symmDiff.mp h).elim (fun z => lim _ z.1) (fun z => bl _ z.1)
  have term (a : ℕ) (ha : a∈range 32) :
      (if a∈D then (7:ℤ) else 0) ≤ (if a∈S then w a else 0) -
        (if a∈sixDeepBasis then w a else 0) := by
    have raw := mem_range.mp ha
    by_cases aS : a∈S <;> by_cases aB : a∈sixDeepBasis
    · simp [D,mem_symmDiff,aS,aB]
    · have c : (7:ℤ)≤w a := sixDeep_add_cost ⟨a,raw⟩ aB
      simpa [D,mem_symmDiff,aS,aB] using c
    · have kn : a∉sixUpperKnown := fun e => aS (known a e)
      have c : w a≤ -7 := sixDeep_remove_cost ⟨a,raw⟩ aB kn
      have d : (7:ℤ)≤ -w a := by omega
      simpa [D,mem_symmDiff,aS,aB] using d
    · simp [D,mem_symmDiff,aS,aB]
  have q := sum_le_sum term
  rw [sum_sub_distrib,sixDeep_sum_extend D dl,sixDeep_sum_extend S lim,
    sixDeep_sum_extend sixDeepBasis bl] at q
  change (∑ _∈D,(7:ℤ)) ≤ (∑ a∈S,sixUpperScore 4 a) -
    (∑ a∈sixDeepBasis,sixUpperScore 4 a) at q
  rw [sixDeep_basis_score,sum_const,nsmul_eq_mul,mul_comm] at q
  simpa only [sub_neg_eq_add] using q

theorem sixDeep_lower (S : Finset ℕ) (lim : ∀ a∈S,a<32) (known : ∀ a∈sixUpperKnown, a∈S) :
    (-93:ℤ)≤∑ a∈S,sixUpperScore 4 a := by
  have q := sixDeep_deficit_cost S lim known
  have non : (0:ℤ)≤((S ∆ sixDeepBasis).card:ℤ) := by positivity
  omega

def sixDeepToggle (a b : Fin 33) : Finset ℕ :=
  sixDeepBasis ∆ (({a.val,b.val} : Finset ℕ).filter (fun k => k<32))

/-- Every upper family of score at most −73 differs from the extreme
family in at most two footprint choices. -/
theorem sixDeep_toggle_cover (S : Finset ℕ) (lim : ∀ a∈S,a<32)
    (known : ∀ a∈sixUpperKnown,a∈S)
    (deep : (∑ a∈S,sixUpperScore 4 a)≤ -73) :
    ∃ a b : Fin 33, S=sixDeepToggle a b := by
  let D := S ∆ sixDeepBasis
  have bnd : (7:ℤ)*(D.card:ℤ) ≤ (∑ a∈S,sixUpperScore 4 a)+93 :=
    sixDeep_deficit_cost S lim known
  have small : D.card≤2 := by omega
  have ub (k : ℕ) (m : k∈D) : k<32 := by
    rcases (mem_symmDiff.mp m) with z|z
    · exact lim _ z.1
    · exact mem_range.mp (mem_filter.mp z.1).1
  have recover : S=sixDeepBasis ∆ D := by
    ext a
    by_cases aS : a∈S <;> by_cases aB : a∈sixDeepBasis <;> simp [D,mem_symmDiff,aS,aB]
  rcases (show D.card=0∨D.card=1∨D.card=2 by omega) with e|e|e
  · refine ⟨32,32,?_⟩
    rw [recover, card_eq_zero.mp e]
    decide +kernel
  · obtain ⟨a,ea⟩ := card_eq_one.mp e
    have aL : a<32 := ub a (ea.symm ▸ (by simp))
    refine ⟨⟨a,by omega⟩,32,?_⟩
    rw [recover,ea]
    congr 1
    ext k
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Or.inl rfl,aL⟩
    · rintro ⟨h,lt⟩
      rcases h with h|rfl
      · exact h
      · omega
  · obtain ⟨a,b,_,e⟩ := card_eq_two.mp e
    have aL : a<32 := ub a (e.symm ▸ (by simp))
    have bL : b<32 := ub b (e.symm ▸ (by simp))
    refine ⟨⟨a,by omega⟩,⟨b,by omega⟩,?_⟩
    rw [recover,e]
    congr 1
    ext k
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · intro z
      exact ⟨z,z.elim (fun h => h.symm ▸ aL) (fun h => h.symm ▸ bL)⟩
    · exact And.left

#print axioms sixDeep_deficit_cost
#print axioms sixDeep_lower
#print axioms sixDeep_toggle_cover
end UnionClosedBoundary.FiniteMask
