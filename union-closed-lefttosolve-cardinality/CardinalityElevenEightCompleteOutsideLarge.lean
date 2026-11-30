import CardinalityElevenEncoding
import CardinalityElevenEightTree0
import CardinalityElevenEightTree1
import CardinalityElevenEightTree2
import CardinalityElevenEightTree4
import CardinalityElevenEightTree5

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

set_option maxRecDepth 50000
set_option maxHeartbeats 17000000

def eightLargeShape : OmissionShape := List.replicate 7 (1,0) ++ [(1,3)]

def elevenEightOtherAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) :=
  [
  ⟨eightTree0Shape, eightTree0Node0⟩,
  ⟨eightTree1Shape, eightTree1Node0⟩,
  ⟨eightTree2Shape, eightTree2Node0⟩,
  ⟨eightTree4Shape, eightTree4Node0⟩,
  ⟨eightTree5Shape, eightTree5Node0⟩]

theorem elevenEightOtherAtlas_count : elevenEightOtherAtlas.length = 5 := rfl

theorem elevenEightBoards_covered : ∀ s ∈ (elevenBoardsWithCoatoms 8),
    s = eightLargeShape ∨ s ∈ elevenEightOtherAtlas.map Sigma.fst := by decide +kernel

/-- All eleven-point eight-coatom families outside the large block have
checked certificates. The only remaining step is the large block. -/
theorem cardinalityWeighted_eleven_eight_reduce_to_large
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (eight : (F.filter (fun A => A.card=10)).card=8)
    (cube : ∀ E : OmissionShapeEncoding 11 F U, E.shape = eightLargeShape →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 8 eight
  intro E em hmin
  rcases elevenEightBoards_covered E.shape em with sh | atlas
  · exact cube E sh hmin
  obtain ⟨W, _, eq⟩ := List.mem_map.mp atlas
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ W.2)

#print axioms elevenEightBoards_covered
#print axioms cardinalityWeighted_eleven_eight_reduce_to_large
end UnionClosedBoundary.FiniteMask
