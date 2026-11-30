import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree3Orbit0
import CardinalityElevenSixTree3Leaf1
import CardinalityElevenSixTree3Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree3Node0 : ShapeUnsat 11 sixTree3Shape sixTree3Fix0 :=
  .orbit 515 sixTree3Wires0 sixTree3OrbitOK0 sixTree3Node1 sixTree3Node2

theorem cardinalityWeighted_eleven_six_shape_3
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree3Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree3Node0)

#print axioms cardinalityWeighted_eleven_six_shape_3
end UnionClosedBoundary.FiniteMask
