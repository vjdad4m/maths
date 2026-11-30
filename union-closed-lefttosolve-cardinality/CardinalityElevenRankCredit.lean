import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

/-- Direct eleven-point rank budget, keeping each rank's total contribution. -/
theorem cardinalityWeighted_eleven_rank_credit
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 11)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hcredit : 23 * (F.filter (fun A => A.card = 3)).card +
      19 * (F.filter (fun A => A.card = 4)).card +
      11 * (F.filter (fun A => A.card = 5)).card ≤
      110 + 1 * (F.filter (fun A => A.card = 6)).card +
      17 * (F.filter (fun A => A.card = 7)).card +
      37 * (F.filter (fun A => A.card = 8)).card +
      61 * (F.filter (fun A => A.card = 9)).card +
      89 * (F.filter (fun A => A.card = 10)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let z (r : Nat) := F.filter (fun A => A.card = r)
  have terms (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 121 else 0) + (if A.card = 0 then -11 else 0) +
        (if A.card = 3 then -23 else 0) + (if A.card = 4 then -19 else 0) +
        (if A.card = 5 then -11 else 0) + (if A.card = 6 then 1 else 0) +
        (if A.card = 7 then 17 else 0) + (if A.card = 8 then 37 else 0) +
        (if A.card = 9 then 61 else 0) + (if A.card = 10 then 89 else 0) := by
    have hmax := card_le_card (hsub A ha)
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hshort A ha h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have he : A = U ↔ A.card = 11 := by
      constructor
      · rintro rfl; exact hU
      · intro h10; exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp only [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 ∨ A.card = 10 ∨ A.card = 11 by omega)
      with j|j|j|j|j|j|j|j|j|j <;> rw [j] <;> decide
  have ht : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl; exact htop
  have hz : (z 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm
  have hz' : ((z 0).card : ℤ) ≤ 1 := by exact_mod_cast hz
  have hbudget : 23*((z 3).card : ℤ) + 19*(z 4).card + 11*(z 5).card ≤
      110 + 1*(z 6).card + 17*(z 7).card + 37*(z 8).card + 61*(z 9).card + 89*(z 10).card := by
    exact_mod_cast hcredit
  have htotal : 0 ≤ ∑ A ∈ F, w A := by
    rw [sum_congr rfl terms]
    simp only [sum_add_distrib,← sum_filter,ht,sum_const,nsmul_eq_mul]
    change 0 ≤ 121 + ((z 0).card : ℤ)*(-11) + (z 3).card*(-23) + (z 4).card*(-19) +
      (z 5).card*(-11) + (z 6).card*1 + (z 7).card*17 + (z 8).card*37 + (z 9).card*61 + (z 10).card*89
    omega
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simpa only [score,sum_comm (s := U) (t := F)] using htotal
  by_contra hn
  have hneg : ∀ k ∈ U, score F k ≤ -1 := by
    intro k _
    have h := lt_of_not_ge (fun hh => hn ⟨k,(score_nonneg_iff F k).1 hh⟩)
    omega
  have hh := sum_le_sum hneg
  simp only [sum_const,nsmul_eq_mul,hU] at hh
  omega

#print axioms cardinalityWeighted_eleven_rank_credit
end UnionClosedBoundary
