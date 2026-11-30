import CardinalityElevenFiveShape2
import CardinalityElevenFiveShape3
import CardinalityElevenFiveShape4
import CardinalityElevenFiveShape5
import CardinalityElevenFiveShape7
import CardinalityElevenFiveShape9
import CardinalityElevenFiveShape10
import CardinalityElevenFiveShape11
import CardinalityElevenFiveShape12
import CardinalityElevenFiveShape13
import CardinalityElevenFiveShape15
import CardinalityElevenFiveShape16
import CardinalityElevenFiveShape17
import CardinalityElevenFiveShape20
import CardinalityElevenFiveShape21
import CardinalityElevenFiveShape27
import CardinalityElevenFiveShape28
import CardinalityElevenFiveShape29
import CardinalityElevenFiveShape30
import CardinalityElevenFiveShape31
import CardinalityElevenFiveShape37
import CardinalityElevenFiveShape38
import CardinalityElevenFiveShape39
import CardinalityElevenFiveShape43
import CardinalityElevenFiveShape45
import CardinalityElevenFiveShape46

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

/-- Direct exact integer certificates for five-coatom omission shapes. -/
def elevenFiveDirectAtlas : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenFiveShape2, elevenFiveShapeProof2⟩,
  ⟨elevenFiveShape3, elevenFiveShapeProof3⟩,
  ⟨elevenFiveShape4, elevenFiveShapeProof4⟩,
  ⟨elevenFiveShape5, elevenFiveShapeProof5⟩,
  ⟨elevenFiveShape7, elevenFiveShapeProof7⟩,
  ⟨elevenFiveShape9, elevenFiveShapeProof9⟩,
  ⟨elevenFiveShape10, elevenFiveShapeProof10⟩,
  ⟨elevenFiveShape11, elevenFiveShapeProof11⟩,
  ⟨elevenFiveShape12, elevenFiveShapeProof12⟩,
  ⟨elevenFiveShape13, elevenFiveShapeProof13⟩,
  ⟨elevenFiveShape15, elevenFiveShapeProof15⟩,
  ⟨elevenFiveShape16, elevenFiveShapeProof16⟩,
  ⟨elevenFiveShape17, elevenFiveShapeProof17⟩,
  ⟨elevenFiveShape20, elevenFiveShapeProof20⟩,
  ⟨elevenFiveShape21, elevenFiveShapeProof21⟩,
  ⟨elevenFiveShape27, elevenFiveShapeProof27⟩,
  ⟨elevenFiveShape28, elevenFiveShapeProof28⟩,
  ⟨elevenFiveShape29, elevenFiveShapeProof29⟩,
  ⟨elevenFiveShape30, elevenFiveShapeProof30⟩,
  ⟨elevenFiveShape31, elevenFiveShapeProof31⟩,
  ⟨elevenFiveShape37, elevenFiveShapeProof37⟩,
  ⟨elevenFiveShape38, elevenFiveShapeProof38⟩,
  ⟨elevenFiveShape39, elevenFiveShapeProof39⟩,
  ⟨elevenFiveShape43, elevenFiveShapeProof43⟩,
  ⟨elevenFiveShape45, elevenFiveShapeProof45⟩,
  ⟨elevenFiveShape46, elevenFiveShapeProof46⟩]

theorem elevenFiveDirectAtlas_count : elevenFiveDirectAtlas.length = 26 := rfl

theorem cardinalityWeighted_eleven_five_direct
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card)
    (checked : E.shape ∈ elevenFiveDirectAtlas.map Sigma.fst) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  obtain ⟨D, _, eq⟩ := List.mem_map.mp checked
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (eq ▸ D.2)

#print axioms cardinalityWeighted_eleven_five_direct
end UnionClosedBoundary.FiniteMask
