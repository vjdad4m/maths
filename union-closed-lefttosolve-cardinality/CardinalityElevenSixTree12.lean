import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree12Orbit0
import CardinalityElevenSixTree12Orbit1
import CardinalityElevenSixTree12Orbit2
import CardinalityElevenSixTree12Orbit3
import CardinalityElevenSixTree12Orbit4
import CardinalityElevenSixTree12Orbit5
import CardinalityElevenSixTree12Orbit6
import CardinalityElevenSixTree12Orbit7
import CardinalityElevenSixTree12Leaf8
import CardinalityElevenSixTree12Leaf9
import CardinalityElevenSixTree12Leaf10
import CardinalityElevenSixTree12Leaf11
import CardinalityElevenSixTree12Leaf12
import CardinalityElevenSixTree12Leaf13
import CardinalityElevenSixTree12Leaf14
import CardinalityElevenSixTree12Leaf15
import CardinalityElevenSixTree12Orbit16
import CardinalityElevenSixTree12Orbit17
import CardinalityElevenSixTree12Orbit18
import CardinalityElevenSixTree12Orbit19
import CardinalityElevenSixTree12Leaf20
import CardinalityElevenSixTree12Leaf21
import CardinalityElevenSixTree12Leaf22
import CardinalityElevenSixTree12Leaf23
import CardinalityElevenSixTree12Leaf24

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree12Node19 : ShapeUnsat 11 sixTree12Shape sixTree12Fix19 :=
  .orbit 140 sixTree12Wires19 sixTree12OrbitOK19 sixTree12Node20 sixTree12Node21

private def sixTree12Node18 : ShapeUnsat 11 sixTree12Shape sixTree12Fix18 :=
  .orbit 69 sixTree12Wires18 sixTree12OrbitOK18 sixTree12Node19 sixTree12Node22

private def sixTree12Node17 : ShapeUnsat 11 sixTree12Shape sixTree12Fix17 :=
  .orbit 13 sixTree12Wires17 sixTree12OrbitOK17 sixTree12Node18 sixTree12Node23

private def sixTree12Node16 : ShapeUnsat 11 sixTree12Shape sixTree12Fix16 :=
  .orbit 133 sixTree12Wires16 sixTree12OrbitOK16 sixTree12Node17 sixTree12Node24

private def sixTree12Node7 : ShapeUnsat 11 sixTree12Shape sixTree12Fix7 :=
  .orbit 195 sixTree12Wires7 sixTree12OrbitOK7 sixTree12Node8 sixTree12Node9

private def sixTree12Node6 : ShapeUnsat 11 sixTree12Shape sixTree12Fix6 :=
  .orbit 71 sixTree12Wires6 sixTree12OrbitOK6 sixTree12Node7 sixTree12Node10

private def sixTree12Node5 : ShapeUnsat 11 sixTree12Shape sixTree12Fix5 :=
  .orbit 448 sixTree12Wires5 sixTree12OrbitOK5 sixTree12Node6 sixTree12Node11

private def sixTree12Node4 : ShapeUnsat 11 sixTree12Shape sixTree12Fix4 :=
  .orbit 1600 sixTree12Wires4 sixTree12OrbitOK4 sixTree12Node5 sixTree12Node12

private def sixTree12Node3 : ShapeUnsat 11 sixTree12Shape sixTree12Fix3 :=
  .orbit 1537 sixTree12Wires3 sixTree12OrbitOK3 sixTree12Node4 sixTree12Node13

private def sixTree12Node2 : ShapeUnsat 11 sixTree12Shape sixTree12Fix2 :=
  .orbit 7 sixTree12Wires2 sixTree12OrbitOK2 sixTree12Node3 sixTree12Node14

private def sixTree12Node1 : ShapeUnsat 11 sixTree12Shape sixTree12Fix1 :=
  .orbit 193 sixTree12Wires1 sixTree12OrbitOK1 sixTree12Node2 sixTree12Node15

def sixTree12Node0 : ShapeUnsat 11 sixTree12Shape sixTree12Fix0 :=
  .orbit 67 sixTree12Wires0 sixTree12OrbitOK0 sixTree12Node1 sixTree12Node16

theorem cardinalityWeighted_eleven_six_shape_12
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree12Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree12Node0)

#print axioms cardinalityWeighted_eleven_six_shape_12
end UnionClosedBoundary.FiniteMask
