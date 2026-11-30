import CardinalityElevenEncoding
import CardinalityElevenSixDirectAtlas
import CardinalityElevenSixLargeBlock
import CardinalityElevenSixTree0
import CardinalityElevenSixTree1
import CardinalityElevenSixTree2
import CardinalityElevenSixTree3
import CardinalityElevenSixTree6
import CardinalityElevenSixTree7
import CardinalityElevenSixTree10
import CardinalityElevenSixTree11
import CardinalityElevenSixTree12
import CardinalityElevenSixTree16
import CardinalityElevenSixTree17
import CardinalityElevenSixTree18
import CardinalityElevenSixTree19
import CardinalityElevenSixTree20
import CardinalityElevenSixTree21
import CardinalityElevenSixTree22

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

set_option maxRecDepth 50000
set_option maxHeartbeats 17000000

def elevenSixOtherAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) :=
  elevenSixDirectAtlas ++ [
  ⟨sixTree0Shape, sixTree0Node0⟩,
  ⟨sixTree1Shape, sixTree1Node0⟩,
  ⟨sixTree2Shape, sixTree2Node0⟩,
  ⟨sixTree3Shape, sixTree3Node0⟩,
  ⟨sixTree6Shape, sixTree6Node0⟩,
  ⟨sixTree7Shape, sixTree7Node0⟩,
  ⟨sixTree10Shape, sixTree10Node0⟩,
  ⟨sixTree11Shape, sixTree11Node0⟩,
  ⟨sixTree12Shape, sixTree12Node0⟩,
  ⟨sixTree16Shape, sixTree16Node0⟩,
  ⟨sixTree17Shape, sixTree17Node0⟩,
  ⟨sixTree18Shape, sixTree18Node0⟩,
  ⟨sixTree19Shape, sixTree19Node0⟩,
  ⟨sixTree20Shape, sixTree20Node0⟩,
  ⟨sixTree21Shape, sixTree21Node0⟩,
  ⟨sixTree22Shape, sixTree22Node0⟩]

theorem elevenSixOtherAtlas_count : elevenSixOtherAtlas.length = 23 := rfl

theorem elevenSixBoards_covered : ∀ s ∈ (elevenBoardsWithCoatoms 6),
    s = sixLargeShape ∨ s ∈ elevenSixOtherAtlas.map Sigma.fst := by decide +kernel

/-- All eleven-point six-coatom families outside the large block have
checked certificates. The only remaining step is the large block. -/
theorem cardinalityWeighted_eleven_six_reduce_to_large
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (six : (F.filter (fun A => A.card=10)).card=6)
    (cube : ∀ E : OmissionShapeEncoding 11 F U, E.shape = sixLargeShape →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 6 six
  intro E em hmin
  rcases elevenSixBoards_covered E.shape em with sh | atlas
  · exact cube E sh hmin
  obtain ⟨W, _, eq⟩ := List.mem_map.mp atlas
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ W.2)

#print axioms elevenSixBoards_covered
#print axioms cardinalityWeighted_eleven_six_reduce_to_large
end UnionClosedBoundary.FiniteMask
