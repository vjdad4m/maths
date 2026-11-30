import CardinalityElevenEightCompleteOutsideLarge
import CardinalityElevenEightTree3

namespace UnionClosedBoundary.FiniteMask
open Finset

/-- The cardinality-weighted union-closed inequality on eleven points
when the family has exactly eight ten-element members. All six
omission shapes have checked exact certificates. -/
theorem cardinalityWeighted_eleven_exactly_eight
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (eight : (F.filter (fun A => A.card=10)).card=8) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  apply cardinalityWeighted_eleven_eight_reduce_to_large F U htop hU hsub hu eight
  intro E sh hmin
  exact cardinalityWeighted_eleven_eight_shape_3 E hsub hu hmin
    (sh.trans (show eightLargeShape=eightTree3Shape from rfl))

#print axioms cardinalityWeighted_eleven_exactly_eight
end UnionClosedBoundary.FiniteMask
