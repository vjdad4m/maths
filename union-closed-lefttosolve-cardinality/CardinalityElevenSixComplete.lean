import CardinalityElevenSixCompleteOutsideLarge
import CardinalityElevenReplaySix

namespace UnionClosedBoundary.FiniteMask
open Finset

/-- The eleven-point cardinality-weighted inequality for families with
exactly six ten-element members, including the large omission block. -/
theorem cardinalityWeighted_eleven_exactly_six
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (count : (F.filter (fun A => A.card=10)).card=6) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_six_reduce_to_large F U htop hU hsub hu count
  intro E sh hmin
  exact cardinalityElevenReplaySixSound E hsub hu hmin
    (sh.trans (show sixLargeShape=cardinalityElevenReplaySixShape from rfl))

#print axioms cardinalityWeighted_eleven_exactly_six
end UnionClosedBoundary.FiniteMask
