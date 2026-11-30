import CardinalityNineFewSevensNoEight
import CardinalityNineManySevensNoEight

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The cardinality-weighted union-closed inequality on nine points
whenever the family has no eight-element member. -/
theorem cardinalityWeighted_nine_no_eight
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 9)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn8 : ∀ A ∈ F, A.card ≠ 8) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  by_cases hsm : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hN,h2⟩ := hsm
    have u := card_pos.mpr hN
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with h|h
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      apply cardinalityWeighted_toggle F {x} x hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h
      exact cardinalityWeighted_of_pair F hxy hA hu
  have hmin (A : Finset V) (ha : A ∈ F) (hn : A.Nonempty) : 3 ≤ A.card := by
    by_contra! h
    exact hsm ⟨A,ha,hn,by omega⟩
  let E := F.filter (fun A => A.card = 7)
  by_cases e3 : 3 ≤ E.card
  · exact cardinalityWeighted_nine_no_eight_many_sevens F U htop hU hsub hu hmin hn8 e3
  by_cases e0 : E.card = 0
  · apply cardinalityWeighted_nine_no_seven_eight F U htop hU hsub hu hmin
    intro A ha hAU
    have hc := card_le_card (hsub _ ha)
    rw [hU] at hc
    have h9 : A.card ≠ 9 := fun h => hAU (eq_of_subset_of_card_le (hsub _ ha) (by omega))
    have h7 : A.card ≠ 7 := by
      intro h
      have q : A ∈ E := mem_filter.mpr ⟨ha,h⟩
      rw [card_eq_zero.mp e0] at q
      exact notMem_empty _ q
    have := hn8 _ ha
    omega
  exact cardinalityWeighted_nine_no_eight_few_sevens F U E.card htop hU hsub hu hmin hn8
    (by omega) rfl

#print axioms cardinalityWeighted_nine_no_eight
end UnionClosedBoundary
