import CardinalityElevenFiveEncoding
import CardinalityElevenFiveDirectAtlas
import CardinalityElevenFiveCubePatterns
import CardinalityElevenFiveTree0
import CardinalityElevenFiveTree1
import CardinalityElevenFiveTree6
import CardinalityElevenFiveTree8
import CardinalityElevenFiveTree14
import CardinalityElevenFiveTree18
import CardinalityElevenFiveTree19
import CardinalityElevenFiveTree22
import CardinalityElevenFiveTree23
import CardinalityElevenFiveTree24
import CardinalityElevenFiveTree26
import CardinalityElevenFiveTree32
import CardinalityElevenFiveTree33
import CardinalityElevenFiveTree34
import CardinalityElevenFiveTree35
import CardinalityElevenFiveTree36
import CardinalityElevenFiveTree40
import CardinalityElevenFiveTree41
import CardinalityElevenFiveTree42
import CardinalityElevenFiveTree44

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape)

set_option maxRecDepth 50000
set_option maxHeartbeats 17000000

def elevenFiveOtherAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) :=
  elevenFiveDirectAtlas ++ [
  ⟨fiveTree0Shape, fiveTree0Node0⟩,
  ⟨fiveTree1Shape, fiveTree1Node0⟩,
  ⟨fiveTree6Shape, fiveTree6Node0⟩,
  ⟨fiveTree8Shape, fiveTree8Node0⟩,
  ⟨fiveTree14Shape, fiveTree14Node0⟩,
  ⟨fiveTree18Shape, fiveTree18Node0⟩,
  ⟨fiveTree19Shape, fiveTree19Node0⟩,
  ⟨fiveTree22Shape, fiveTree22Node0⟩,
  ⟨fiveTree23Shape, fiveTree23Node0⟩,
  ⟨fiveTree24Shape, fiveTree24Node0⟩,
  ⟨fiveTree26Shape, fiveTree26Node0⟩,
  ⟨fiveTree32Shape, fiveTree32Node0⟩,
  ⟨fiveTree33Shape, fiveTree33Node0⟩,
  ⟨fiveTree34Shape, fiveTree34Node0⟩,
  ⟨fiveTree35Shape, fiveTree35Node0⟩,
  ⟨fiveTree36Shape, fiveTree36Node0⟩,
  ⟨fiveTree40Shape, fiveTree40Node0⟩,
  ⟨fiveTree41Shape, fiveTree41Node0⟩,
  ⟨fiveTree42Shape, fiveTree42Node0⟩,
  ⟨fiveTree44Shape, fiveTree44Node0⟩]

theorem elevenFiveOtherAtlas_count : elevenFiveOtherAtlas.length = 46 := rfl

theorem elevenFiveBoards_covered : ∀ s ∈ elevenFiveBoards,
    s = fiveCubeShape ∨ s ∈ elevenFiveOtherAtlas.map Sigma.fst := by decide +kernel

/-- All eleven-point five-coatom families outside the large block have
checked certificates. The only remaining step is the large block. -/
theorem cardinalityWeighted_eleven_five_reduce_to_cube
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (five : (F.filter (fun A => A.card=10)).card=5)
    (cube : ∀ E : OmissionShapeEncoding 11 F U, E.shape = fiveCubeShape →
      (∀ A∈F, A.Nonempty → 3≤A.card) →
      ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => y∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  apply cardinalityWeighted_eleven_five_by_profiles F U htop hU hsub hu five
  intro E em hmin
  rcases elevenFiveBoards_covered E.shape em with sh | atlas
  · exact cube E sh hmin
  obtain ⟨W, _, eq⟩ := List.mem_map.mp atlas
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ W.2)

#print axioms elevenFiveBoards_covered
#print axioms cardinalityWeighted_eleven_five_reduce_to_cube
end UnionClosedBoundary.FiniteMask
