import CardinalitySevenComplete
import CardinalityQuarticsTriplesQuintics
import CardinalityEightNoMiddle

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Direct eight-point rank averaging, using every large member's
exact score and at most one empty-set penalty. -/
theorem cardinalityWeighted_eight_direct_rank_credit
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hcredit : 11 * (F.filter (fun A => A.card = 3)).card +
      4 * (F.filter (fun A => A.card = 4)).card ≤
      63 + 7 * (F.filter (fun A => A.card = 5)).card +
      22 * (F.filter (fun A => A.card = 6)).card +
      41 * (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let z (r : Nat) := F.filter (fun A => A.card = r)
  have terms (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 64 else 0) + (if A.card = 0 then -8 else 0) +
        (if A.card = 3 then -11 else 0) + (if A.card = 4 then -4 else 0) +
        (if A.card = 5 then 7 else 0) + (if A.card = 6 then 22 else 0) +
        (if A.card = 7 then 41 else 0) := by
    have hmax := card_le_card (hsub A ha)
    have hlow : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (hshort A ha h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    have he : A = U ↔ A.card = 8 := by
      constructor
      · rintro rfl; exact hU
      · intro h8; exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp only [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j|j|j|j|j <;> rw [j] <;> decide
  have ht : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl; exact htop
  have hz : (z 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    exact (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm
  have hz' : ((z 0).card : ℤ) ≤ 1 := by exact_mod_cast hz
  have hbudget : 11*((z 3).card : ℤ) + 4*(z 4).card ≤
      63 + 7*(z 5).card + 22*(z 6).card + 41*(z 7).card := by
    exact_mod_cast hcredit
  have htotal : -8 < ∑ A ∈ F, w A := by
    rw [sum_congr rfl terms]
    simp only [sum_add_distrib,← sum_filter,ht,sum_const,nsmul_eq_mul]
    change -8 < 64 + ((z 0).card : ℤ)*(-8) + (z 3).card*(-11) + (z 4).card*(-4) +
      (z 5).card*7 + (z 6).card*22 + (z 7).card*41
    omega
  have hsum : -8 < ∑ k ∈ U, score F k := by
    simpa only [score,sum_comm (s := U) (t := F)] using htotal
  by_contra hn
  have hneg : ∀ k ∈ U, score F k ≤ -1 := by
    intro k _
    have h := lt_of_not_ge (fun hh => hn ⟨k,(score_nonneg_iff F k).1 hh⟩)
    omega
  have hh := sum_le_sum hneg
  simp only [sum_const,nsmul_eq_mul,hU] at hh
  omega

/-- A complementary rank bound from charging repeated triples inside
quartics to the quintics they force. -/
theorem eight_quartics_bounded_by_quintics
    (F : Finset (Finset V)) (U : Finset V)
    (hU : U.card = 8) (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    4 * (F.filter (fun A => A.card = 4)).card ≤
      56 + 10*(F.filter (fun A => A.card = 5)).card := by
  classical
  let A := F.filter (fun X => X.card = 4)
  let B := F.filter (fun X => X.card = 5)
  have hb := four_quartics_le_triples_plus_ten_quintics A B U
    (fun X hx => ⟨hsub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    (fun X hx => ⟨hsub X (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    (fun X hx Y hy _ hi => by
      obtain ⟨hx,hX4⟩ := mem_filter.mp hx
      obtain ⟨hy,hY4⟩ := mem_filter.mp hy
      have hh := card_union_add_card_inter X Y
      exact mem_filter.mpr ⟨hu X hx Y hy,by omega⟩)
  rw [hU] at hb
  exact hb

#print axioms cardinalityWeighted_eight_direct_rank_credit
#print axioms eight_quartics_bounded_by_quintics
end UnionClosedBoundary
