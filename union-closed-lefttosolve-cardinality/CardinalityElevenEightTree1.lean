import CardinalityElevenFiveCubeCertLift
import CardinalityElevenEightTree1Orbit0
import CardinalityElevenEightTree1Orbit1
import CardinalityElevenEightTree1Orbit2
import CardinalityElevenEightTree1Leaf3
import CardinalityElevenEightTree1Leaf4
import CardinalityElevenEightTree1Leaf5
import CardinalityElevenEightTree1Orbit6
import CardinalityElevenEightTree1Leaf7
import CardinalityElevenEightTree1Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def eightTree1Node6 : ShapeUnsat 11 eightTree1Shape eightTree1Fix6 :=
  .orbit 25 eightTree1Wires6 eightTree1OrbitOK6 eightTree1Node7 eightTree1Node8

private def eightTree1Node2 : ShapeUnsat 11 eightTree1Shape eightTree1Fix2 :=
  .orbit 15 eightTree1Wires2 eightTree1OrbitOK2 eightTree1Node3 eightTree1Node4

private def eightTree1Node1 : ShapeUnsat 11 eightTree1Shape eightTree1Fix1 :=
  .orbit 1792 eightTree1Wires1 eightTree1OrbitOK1 eightTree1Node2 eightTree1Node5

def eightTree1Node0 : ShapeUnsat 11 eightTree1Shape eightTree1Fix0 :=
  .orbit 7 eightTree1Wires0 eightTree1OrbitOK0 eightTree1Node1 eightTree1Node6

theorem cardinalityWeighted_eleven_eight_shape_1
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=eightTree1Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ eightTree1Node0)

#print axioms cardinalityWeighted_eleven_eight_shape_1
end UnionClosedBoundary.FiniteMask
