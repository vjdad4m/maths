import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree11Orbit0
import CardinalityElevenSixTree11Leaf1
import CardinalityElevenSixTree11Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree11Node0 : ShapeUnsat 11 sixTree11Shape sixTree11Fix0 :=
  .orbit 67 sixTree11Wires0 sixTree11OrbitOK0 sixTree11Node1 sixTree11Node2

theorem cardinalityWeighted_eleven_six_shape_11
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree11Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree11Node0)

#print axioms cardinalityWeighted_eleven_six_shape_11
end UnionClosedBoundary.FiniteMask
