import CardinalityBlockFiberFourAudit
import CardinalityBlockFiberFourTransport
import Mathlib.Tactic.Ring

namespace UnionClosedBoundary
open Finset
open FiniteMask (code)

private theorem fourFiberForm_base (c a : ℕ) :
    fourFiberForm c 0 a = fourFiberForm 2 0 a +
      ((c:ℤ)-2)*(fourFiberForm 1 0 a - fourFiberForm 0 0 a) := by
  unfold fourFiberForm
  cases a.testBit 0
  all_goals (simp; try ring)

private theorem fourFiberForm_ray (c r a : ℕ) :
    fourFiberForm c r a = fourFiberForm 3 1 a +
      ((r:ℤ)-1)*(fourFiberForm 2 1 a - fourFiberForm 0 0 a) +
      ((c:ℤ)-(2*(r:ℤ)+1))*(fourFiberForm 1 0 a - fourFiberForm 0 0 a) := by
  unfold fourFiberForm
  cases a.testBit 0
  all_goals (simp; try ring)

/-- Four blocks of sizes c, 1, 1, 1. If c ≥ 2 and
2r + 1 ≤ c, every full-pattern union-closed fiber has a
nonnegative sum of the four representative scores. -/
theorem blockFiber_four_long (c r : ℕ) (c2 : 2≤c) (bound : 2*r+1≤c)
    (H : Finset (Finset (Fin 4))) (top : (univ : Finset (Fin 4))∈H)
    (hu : ∀ A∈H,∀ B∈H,A∪B∈H) :
    0≤∑ Q∈H,blockFiberWeight (fourFiberSizes c) r Q := by
  classical
  let m := fourFiberFamilyCode H
  let f (t u : ℕ) := ∑ Q∈H, fourFiberForm t u (code Q)
  have h := checked_fourFiberCounter m (fourFiberFamilyCode_le H top) (fourFiberFamilyCode_lt H)
  have cl := fourFiberFamilyClosed H hu
  unfold fourFiberCounter at h
  rw [show m=fourFiberFamilyCode H from rfl,cl,Bool.and_true,fourFiberBad] at h
  simp only [decide_eq_false_iff_not] at h
  simp only [fourFiberBoard_eq] at h
  have b : 0≤f 1 0-f 0 0 := by
    have : ¬ f 1 0 < f 0 0 := fun z => h (Or.inl z)
    omega
  have d : 0≤f 2 1-f 0 0 := by
    have : ¬ f 2 1 < f 0 0 := fun z => h (Or.inr (Or.inl z))
    omega
  have p : 0≤f 2 0 := le_of_not_gt (fun z => h (Or.inr (Or.inr (Or.inl z))))
  have q : 0≤f 3 1 := le_of_not_gt (fun z => h (Or.inr (Or.inr (Or.inr z))))
  rw [←fourFiberBoard_forms,fourFiberBoard_eq]
  change 0≤f c r
  by_cases e : r=0
  · subst r
    have form : f c 0=f 2 0+((c:ℤ)-2)*(f 1 0-f 0 0) := by
      unfold f
      simp_rw [fourFiberForm_base c]
      rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
    rw [form]
    exact add_nonneg p (mul_nonneg (by omega) b)
  · have form : f c r=f 3 1+((r:ℤ)-1)*(f 2 1-f 0 0)+
        ((c:ℤ)-(2*(r:ℤ)+1))*(f 1 0-f 0 0) := by
      unfold f
      simp_rw [fourFiberForm_ray c r]
      rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_sub_distrib,sum_sub_distrib]
    rw [form]
    exact add_nonneg (add_nonneg q (mul_nonneg (by omega) d)) (mul_nonneg (by omega) b)

#print axioms blockFiber_four_long
end UnionClosedBoundary
