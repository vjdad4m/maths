import CardinalityElevenSixShape4
import CardinalityElevenSixShape5
import CardinalityElevenSixShape8
import CardinalityElevenSixShape9
import CardinalityElevenSixShape14
import CardinalityElevenSixShape15
import CardinalityElevenSixShape23

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

/-- Direct exact integer certificates for six-coatom omission shapes. -/
def elevenSixDirectAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenSixShape4, elevenSixShapeProof4⟩,
  ⟨elevenSixShape5, elevenSixShapeProof5⟩,
  ⟨elevenSixShape8, elevenSixShapeProof8⟩,
  ⟨elevenSixShape9, elevenSixShapeProof9⟩,
  ⟨elevenSixShape14, elevenSixShapeProof14⟩,
  ⟨elevenSixShape15, elevenSixShapeProof15⟩,
  ⟨elevenSixShape23, elevenSixShapeProof23⟩]

theorem elevenSixDirectAtlas_count : elevenSixDirectAtlas.length = 7 := rfl

theorem cardinalityWeighted_eleven_six_direct
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card)
    (checked : E.shape ∈ elevenSixDirectAtlas.map Sigma.fst) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  obtain ⟨D, _, eq⟩ := List.mem_map.mp checked
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ D.2)

#print axioms cardinalityWeighted_eleven_six_direct
end UnionClosedBoundary.FiniteMask
