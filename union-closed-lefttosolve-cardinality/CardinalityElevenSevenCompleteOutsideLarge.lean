import CardinalityElevenEncoding
import CardinalityElevenSevenLargeBlock
import CardinalityElevenSevenTree0
import CardinalityElevenSevenTree1
import CardinalityElevenSevenTree2
import CardinalityElevenSevenTree3
import CardinalityElevenSevenTree4
import CardinalityElevenSevenTree5
import CardinalityElevenSevenTree6
import CardinalityElevenSevenTree8
import CardinalityElevenSevenTree9
import CardinalityElevenSevenTree10
import CardinalityElevenSevenTree11
import CardinalityElevenSevenTree12

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

set_option maxRecDepth 50000
set_option maxHeartbeats 17000000

def elevenSevenOtherAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) :=
  [
  ⟨sevenTree0Shape, sevenTree0Node0⟩,
  ⟨sevenTree1Shape, sevenTree1Node0⟩,
  ⟨sevenTree2Shape, sevenTree2Node0⟩,
  ⟨sevenTree3Shape, sevenTree3Node0⟩,
  ⟨sevenTree4Shape, sevenTree4Node0⟩,
  ⟨sevenTree5Shape, sevenTree5Node0⟩,
  ⟨sevenTree6Shape, sevenTree6Node0⟩,
  ⟨sevenTree8Shape, sevenTree8Node0⟩,
  ⟨sevenTree9Shape, sevenTree9Node0⟩,
  ⟨sevenTree10Shape, sevenTree10Node0⟩,
  ⟨sevenTree11Shape, sevenTree11Node0⟩,
  ⟨sevenTree12Shape, sevenTree12Node0⟩]

theorem elevenSevenOtherAtlas_count : elevenSevenOtherAtlas.length = 12 := rfl

theorem elevenSevenBoards_covered : ∀ s ∈ (elevenBoardsWithCoatoms 7),
    s = sevenLargeShape ∨ s ∈ elevenSevenOtherAtlas.map Sigma.fst := by decide +kernel

/-- All eleven-point seven-coatom families outside the large block have
checked certificates. The only remaining step is the large block. -/
theorem cardinalityWeighted_eleven_seven_reduce_to_large
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (seven : (F.filter (fun A => A.card=10)).card=7)
    (cube : ∀ E : OmissionShapeEncoding 11 F U, E.shape = sevenLargeShape →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 7 seven
  intro E em hmin
  rcases elevenSevenBoards_covered E.shape em with sh | atlas
  · exact cube E sh hmin
  obtain ⟨W, _, eq⟩ := List.mem_map.mp atlas
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ W.2)

#print axioms elevenSevenBoards_covered
#print axioms cardinalityWeighted_eleven_seven_reduce_to_large
end UnionClosedBoundary.FiniteMask
