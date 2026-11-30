import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree0Orbit0
import CardinalityElevenSixTree0Orbit1
import CardinalityElevenSixTree0Orbit2
import CardinalityElevenSixTree0Leaf3
import CardinalityElevenSixTree0Leaf4
import CardinalityElevenSixTree0Leaf5
import CardinalityElevenSixTree0Leaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree0Node2 : ShapeUnsat 11 sixTree0Shape sixTree0Fix2 :=
  .orbit 193 sixTree0Wires2 sixTree0OrbitOK2 sixTree0Node3 sixTree0Node4

private def sixTree0Node1 : ShapeUnsat 11 sixTree0Shape sixTree0Fix1 :=
  .orbit 1027 sixTree0Wires1 sixTree0OrbitOK1 sixTree0Node2 sixTree0Node5

def sixTree0Node0 : ShapeUnsat 11 sixTree0Shape sixTree0Fix0 :=
  .orbit 7 sixTree0Wires0 sixTree0OrbitOK0 sixTree0Node1 sixTree0Node6

theorem cardinalityWeighted_eleven_six_shape_0
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree0Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree0Node0)

#print axioms cardinalityWeighted_eleven_six_shape_0
end UnionClosedBoundary.FiniteMask
