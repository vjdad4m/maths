import CardinalityElevenEncoding
import CardinalityElevenReplayTen

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

theorem elevenTenBoards_covered :
    ∀ s∈elevenBoardsWithCoatoms 10, s=cardinalityElevenReplayTenShape := by
  decide +kernel

/-- Every eleven-point family with exactly ten ten-element members. -/
theorem cardinalityWeighted_eleven_exactly_ten
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (count : (F.filter (fun A => A.card=10)).card=10) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 10 count
  intro E em hmin
  exact cardinalityElevenReplayTenSound E hsub hu hmin (elevenTenBoards_covered E.shape em)

#print axioms elevenTenBoards_covered
#print axioms cardinalityWeighted_eleven_exactly_ten
end UnionClosedBoundary.FiniteMask
