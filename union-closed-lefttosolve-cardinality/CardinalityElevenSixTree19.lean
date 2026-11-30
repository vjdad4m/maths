import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree19Orbit0
import CardinalityElevenSixTree19Leaf1
import CardinalityElevenSixTree19Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree19Node0 : ShapeUnsat 11 sixTree19Shape sixTree19Fix0 :=
  .orbit 19 sixTree19Wires0 sixTree19OrbitOK0 sixTree19Node1 sixTree19Node2

theorem cardinalityWeighted_eleven_six_shape_19
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree19Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree19Node0)

#print axioms cardinalityWeighted_eleven_six_shape_19
end UnionClosedBoundary.FiniteMask
