import CardinalityTwelveNineTiedThreeNoCoreTriples

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

set_option maxRecDepth 25000
set_option maxHeartbeats 15000000

private theorem fixedSmall :
    ∀ p ∈ cardinalityTwelveNineTiedThreeNoCoreTriplesFix0,
      p.2=false ∧ p.1<512 ∧ rank 12 p.1=3 := by
  decide +kernel

/-- Nine independently omitted points and one tied triple, conditional on the
absence of three-element members supported entirely on the singleton blocks. -/
theorem cardinalityWeighted_twelve_nine_tied_three_no_core_triples {V : Type*} [DecidableEq V]
    (F : Finset (Finset V)) (U : Finset V) (E : OmissionShapeEncoding 12 F U)
    (he : E.shape=cardinalityTwelveNineTiedThreeNoCoreTriplesShape)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hfree : ∀ a < 512, rank 12 a=3 → a ∉ F.image E.f) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_contra! rejected
  have neg (x : V) : score F x < 0 := lt_of_not_ge (fun hx =>
    (not_le_of_gt (rejected x)) ((score_nonneg_iff F x).mp hx))
  apply shapeUnsat_sound F U hsub hu hmin _ _ neg
    cardinalityTwelveNineTiedThreeNoCoreTriplesNode0 E he
  intro a b hab
  obtain ⟨rfl,small,triple⟩ := fixedSmall (a,b) hab
  change (if a ∈ F.image E.f then (1:ℤ) else 0)=0
  exact if_neg (hfree a small triple)

#print axioms cardinalityWeighted_twelve_nine_tied_three_no_core_triples
end UnionClosedBoundary.FiniteMask
