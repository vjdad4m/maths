import CardinalitySmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Direct ten-point rank budget, keeping each rank's total contribution. -/
theorem cardinalityWeighted_ten_rank_credit
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 10)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hcredit : 19 * (F.filter (fun A => A.card = 3)).card +
      14 * (F.filter (fun A => A.card = 4)).card +
      5 * (F.filter (fun A => A.card = 5)).card ≤
      90 + 8 * (F.filter (fun A => A.card = 6)).card +
      25 * (F.filter (fun A => A.card = 7)).card +
      46 * (F.filter (fun A => A.card = 8)).card +
      71 * (F.filter (fun A => A.card = 9)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let z (r : Nat) := F.filter (fun A => A.card = r)
  have terms (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 100 else 0) + (if A.card = 0 then -10 else 0) +
        (if A.card = 3 then -19 else 0) + (if A.card = 4 then -14 else 0) +
        (if A.card = 5 then -5 else 0) + (if A.card = 6 then 8 else 0) +
        (if A.card = 7 then 25 else 0) + (if A.card = 8 then 46 else 0) +
        (if A.card = 9 then 71 else 0) := by
    have hmax := card_le_card (hsub A ha)
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hshort A ha h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have he : A = U ↔ A.card = 10 := by
      constructor
      · rintro rfl; exact hU
      · intro h10; exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp only [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 ∨ A.card = 9 ∨ A.card = 10 by omega)
      with j|j|j|j|j|j|j|j|j <;> rw [j] <;> decide
  have ht : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl; exact htop
  have hz : (z 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm
  have hz' : ((z 0).card : ℤ) ≤ 1 := by exact_mod_cast hz
  have hbudget : 19*((z 3).card : ℤ) + 14*(z 4).card + 5*(z 5).card ≤
      90 + 8*(z 6).card + 25*(z 7).card + 46*(z 8).card + 71*(z 9).card := by
    exact_mod_cast hcredit
  have htotal : 0 ≤ ∑ A ∈ F, w A := by
    rw [sum_congr rfl terms]
    simp only [sum_add_distrib,← sum_filter,ht,sum_const,nsmul_eq_mul]
    change 0 ≤ 100 + ((z 0).card : ℤ)*(-10) + (z 3).card*(-19) + (z 4).card*(-14) +
      (z 5).card*(-5) + (z 6).card*8 + (z 7).card*25 + (z 8).card*46 + (z 9).card*71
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

#print axioms cardinalityWeighted_ten_rank_credit
end UnionClosedBoundary
