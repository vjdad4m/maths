import CardinalityElevenEncoding
import CardinalityElevenReplayNine0
import CardinalityElevenReplayNine1
import CardinalityElevenNineTree2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask

def elevenNineProofAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) :=
  [⟨cardinalityElevenReplayNine0Shape, cardinalityElevenReplayNine0Node0⟩,
   ⟨cardinalityElevenReplayNine1Shape, cardinalityElevenReplayNine1Node0⟩,
   ⟨nineTree2Shape, nineTree2Node0⟩]

theorem elevenNineBoards_covered :
    ∀ s ∈ elevenBoardsWithCoatoms 9, s∈elevenNineProofAtlas.map Sigma.fst := by
  decide +kernel

/-- The eleven-point inequality for every family with exactly nine
ten-element members. -/
theorem cardinalityWeighted_eleven_exactly_nine
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (count : (F.filter (fun A => A.card=10)).card=9) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 9 count
  intro E em hmin
  obtain ⟨W,_,eq⟩ := List.mem_map.mp (elevenNineBoards_covered E.shape em)
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ W.2)

#print axioms elevenNineBoards_covered
#print axioms cardinalityWeighted_eleven_exactly_nine
end UnionClosedBoundary.FiniteMask
