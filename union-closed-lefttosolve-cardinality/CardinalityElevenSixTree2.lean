import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree2Orbit0
import CardinalityElevenSixTree2Orbit1
import CardinalityElevenSixTree2Orbit2
import CardinalityElevenSixTree2Orbit3
import CardinalityElevenSixTree2Orbit4
import CardinalityElevenSixTree2Leaf5
import CardinalityElevenSixTree2Leaf6
import CardinalityElevenSixTree2Leaf7
import CardinalityElevenSixTree2Leaf8
import CardinalityElevenSixTree2Leaf9
import CardinalityElevenSixTree2Orbit10
import CardinalityElevenSixTree2Leaf11
import CardinalityElevenSixTree2Leaf12

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree2Node10 : ShapeUnsat 11 sixTree2Shape sixTree2Fix10 :=
  .orbit 517 sixTree2Wires10 sixTree2OrbitOK10 sixTree2Node11 sixTree2Node12

private def sixTree2Node4 : ShapeUnsat 11 sixTree2Shape sixTree2Fix4 :=
  .orbit 263 sixTree2Wires4 sixTree2OrbitOK4 sixTree2Node5 sixTree2Node6

private def sixTree2Node3 : ShapeUnsat 11 sixTree2Shape sixTree2Fix3 :=
  .orbit 1792 sixTree2Wires3 sixTree2OrbitOK3 sixTree2Node4 sixTree2Node7

private def sixTree2Node2 : ShapeUnsat 11 sixTree2Shape sixTree2Fix2 :=
  .orbit 769 sixTree2Wires2 sixTree2OrbitOK2 sixTree2Node3 sixTree2Node8

private def sixTree2Node1 : ShapeUnsat 11 sixTree2Shape sixTree2Fix1 :=
  .orbit 7 sixTree2Wires1 sixTree2OrbitOK1 sixTree2Node2 sixTree2Node9

def sixTree2Node0 : ShapeUnsat 11 sixTree2Shape sixTree2Fix0 :=
  .orbit 259 sixTree2Wires0 sixTree2OrbitOK0 sixTree2Node1 sixTree2Node10

theorem cardinalityWeighted_eleven_six_shape_2
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree2Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree2Node0)

#print axioms cardinalityWeighted_eleven_six_shape_2
end UnionClosedBoundary.FiniteMask
