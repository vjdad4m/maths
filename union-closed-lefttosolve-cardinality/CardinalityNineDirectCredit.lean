import CardinalityEightDirectRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Direct nine-point rank averaging, using every large member's
exact score and at most one empty-set penalty. -/
theorem cardinalityWeighted_nine_direct_rank_credit
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hcredit : 15 * (F.filter (fun A => A.card = 3)).card +
      9 * (F.filter (fun A => A.card = 4)).card ≤
      80 + (F.filter (fun A => A.card = 5)).card +
      15 * (F.filter (fun A => A.card = 6)).card +
      33 * (F.filter (fun A => A.card = 7)).card +
      55 * (F.filter (fun A => A.card = 8)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let z (r : Nat) := F.filter (fun A => A.card = r)
  have terms (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 81 else 0) + (if A.card = 0 then -9 else 0) +
        (if A.card = 3 then -15 else 0) + (if A.card = 4 then -9 else 0) +
        (if A.card = 5 then 1 else 0) + (if A.card = 6 then 15 else 0) +
        (if A.card = 7 then 33 else 0) + (if A.card = 8 then 55 else 0) := by
    have hmax := card_le_card (hsub A ha)
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hshort A ha h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have he : A = U ↔ A.card = 9 := by
      constructor
      · rintro rfl; exact hU
      · intro h8; exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp only [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 by omega) with j|j|j|j|j|j|j|j <;> rw [j] <;> decide
  have ht : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl; exact htop
  have hz : (z 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm
  have hz' : ((z 0).card : ℤ) ≤ 1 := by exact_mod_cast hz
  have hbudget : 15*((z 3).card : ℤ) + 9*(z 4).card ≤
      80 + (z 5).card + 15*(z 6).card + 33*(z 7).card + 55*(z 8).card := by
    exact_mod_cast hcredit
  have htotal : -9 < ∑ A ∈ F, w A := by
    rw [sum_congr rfl terms]
    simp only [sum_add_distrib,← sum_filter,ht,sum_const,nsmul_eq_mul,mul_one]
    change -9 < 81 + ((z 0).card : ℤ)*(-9) + (z 3).card*(-15) + (z 4).card*(-9) +
      (z 5).card + (z 6).card*15 + (z 7).card*33 + (z 8).card*55
    omega
  have hsum : -9 < ∑ k ∈ U, score F k := by
    simpa only [score,sum_comm (s := U) (t := F)] using htotal
  by_contra hn
  have hneg : ∀ k ∈ U, score F k ≤ -1 := by
    intro k _
    have h := lt_of_not_ge (fun hh => hn ⟨k,(score_nonneg_iff F k).1 hh⟩)
    omega
  have hh := sum_le_sum hneg
  simp only [sum_const,nsmul_eq_mul,hU] at hh
  omega

#print axioms cardinalityWeighted_nine_direct_rank_credit
end UnionClosedBoundary
