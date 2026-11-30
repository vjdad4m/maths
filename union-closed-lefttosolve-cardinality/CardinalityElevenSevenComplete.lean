import CardinalityElevenSevenCompleteOutsideLarge
import CardinalityElevenReplaySevenGuard

namespace UnionClosedBoundary.FiniteMask
open Finset

/-- The eleven-point cardinality-weighted inequality for families with
exactly seven ten-element members, including the large omission block. -/
theorem cardinalityWeighted_eleven_exactly_seven
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (count : (F.filter (fun A => A.card=10)).card=7) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_seven_reduce_to_large F U htop hU hsub hu count
  intro E sh hmin
  exact cardinalityElevenReplaySevenGuardSound E hsub hu hmin
    (sh.trans (show sevenLargeShape=cardinalityElevenReplaySevenGuardShape from rfl))

#print axioms cardinalityWeighted_eleven_exactly_seven
end UnionClosedBoundary.FiniteMask
