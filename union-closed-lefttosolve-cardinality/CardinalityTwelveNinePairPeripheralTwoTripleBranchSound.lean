import CardinalityTwelveNinePairPeripheralTwoTripleBranch

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

/-- An exact subcase of the tied-pair-plus-peripheral omission profile:
two particular encoded member triples are both present. -/
theorem cardinalityWeighted_twelve_nine_pair_peripheral_two_triple_branch
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (E : OmissionShapeEncoding 12 F U)
    (he : E.shape=cardinalityTwelveNinePairPeripheralTwoTripleBranchShape)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : 7∈F.image E.f) (h25 : 25∈F.image E.f) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases small : ∃ A∈F, A.Nonempty ∧ A.card≤2
  · obtain ⟨A,hA,hAN,h2⟩ := small
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro D hD
      simpa using (mem_filter.mp hD).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin : ∀ A∈F, A.Nonempty → 3≤A.card := by
    intro A ha hn
    by_contra! h
    exact small ⟨A,ha,hn,by omega⟩
  by_contra! rejected
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (rejected x)) ((score_nonneg_iff F x).mp hx))
  apply shapeUnsat_sound F U hsub hu hmin _ _ neg
    cardinalityTwelveNinePairPeripheralTwoTripleBranchNode0 E he
  intro a b h
  change (a,b)∈[(7,true),(25,true)] at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with j|j
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    simp [lpFamilyValue,h7]
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
    simp [lpFamilyValue,h25]

#print axioms cardinalityWeighted_twelve_nine_pair_peripheral_two_triple_branch
end UnionClosedBoundary.FiniteMask
