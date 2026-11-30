import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree1Orbit0
import CardinalityElevenSevenTree1Orbit1
import CardinalityElevenSevenTree1Orbit2
import CardinalityElevenSevenTree1Orbit3
import CardinalityElevenSevenTree1Leaf4
import CardinalityElevenSevenTree1Leaf5
import CardinalityElevenSevenTree1Leaf6
import CardinalityElevenSevenTree1Leaf7
import CardinalityElevenSevenTree1Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree1Node3 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix3 :=
  .orbit 519 sevenTree1Wires3 sevenTree1OrbitOK3 sevenTree1Node4 sevenTree1Node5

private def sevenTree1Node2 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix2 :=
  .orbit 1537 sevenTree1Wires2 sevenTree1OrbitOK2 sevenTree1Node3 sevenTree1Node6

private def sevenTree1Node1 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix1 :=
  .orbit 7 sevenTree1Wires1 sevenTree1OrbitOK1 sevenTree1Node2 sevenTree1Node7

def sevenTree1Node0 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix0 :=
  .orbit 515 sevenTree1Wires0 sevenTree1OrbitOK0 sevenTree1Node1 sevenTree1Node8

theorem cardinalityWeighted_eleven_seven_shape_1
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree1Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree1Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_1
end UnionClosedBoundary.FiniteMask
