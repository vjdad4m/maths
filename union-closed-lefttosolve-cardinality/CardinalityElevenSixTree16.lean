import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree16Orbit0
import CardinalityElevenSixTree16Orbit1
import CardinalityElevenSixTree16Orbit2
import CardinalityElevenSixTree16Orbit3
import CardinalityElevenSixTree16Orbit4
import CardinalityElevenSixTree16Orbit5
import CardinalityElevenSixTree16Orbit6
import CardinalityElevenSixTree16Leaf7
import CardinalityElevenSixTree16Leaf8
import CardinalityElevenSixTree16Leaf9
import CardinalityElevenSixTree16Leaf10
import CardinalityElevenSixTree16Leaf11
import CardinalityElevenSixTree16Leaf12
import CardinalityElevenSixTree16Leaf13
import CardinalityElevenSixTree16Leaf14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree16Node6 : ShapeUnsat 11 sixTree16Shape sixTree16Fix6 :=
  .orbit 1537 sixTree16Wires6 sixTree16OrbitOK6 sixTree16Node7 sixTree16Node8

private def sixTree16Node5 : ShapeUnsat 11 sixTree16Shape sixTree16Fix5 :=
  .orbit 385 sixTree16Wires5 sixTree16OrbitOK5 sixTree16Node6 sixTree16Node9

private def sixTree16Node4 : ShapeUnsat 11 sixTree16Shape sixTree16Fix4 :=
  .orbit 49 sixTree16Wires4 sixTree16OrbitOK4 sixTree16Node5 sixTree16Node10

private def sixTree16Node3 : ShapeUnsat 11 sixTree16Shape sixTree16Fix3 :=
  .orbit 7 sixTree16Wires3 sixTree16OrbitOK3 sixTree16Node4 sixTree16Node11

private def sixTree16Node2 : ShapeUnsat 11 sixTree16Shape sixTree16Fix2 :=
  .orbit 35 sixTree16Wires2 sixTree16OrbitOK2 sixTree16Node3 sixTree16Node12

private def sixTree16Node1 : ShapeUnsat 11 sixTree16Shape sixTree16Fix1 :=
  .orbit 161 sixTree16Wires1 sixTree16OrbitOK1 sixTree16Node2 sixTree16Node13

def sixTree16Node0 : ShapeUnsat 11 sixTree16Shape sixTree16Fix0 :=
  .orbit 131 sixTree16Wires0 sixTree16OrbitOK0 sixTree16Node1 sixTree16Node14

theorem cardinalityWeighted_eleven_six_shape_16
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree16Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree16Node0)

#print axioms cardinalityWeighted_eleven_six_shape_16
end UnionClosedBoundary.FiniteMask
