import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree18Orbit0
import CardinalityElevenSixTree18Orbit1
import CardinalityElevenSixTree18Orbit2
import CardinalityElevenSixTree18Orbit3
import CardinalityElevenSixTree18Orbit4
import CardinalityElevenSixTree18Orbit5
import CardinalityElevenSixTree18Orbit6
import CardinalityElevenSixTree18Orbit7
import CardinalityElevenSixTree18Orbit8
import CardinalityElevenSixTree18Orbit9
import CardinalityElevenSixTree18Orbit10
import CardinalityElevenSixTree18Orbit11
import CardinalityElevenSixTree18Leaf12
import CardinalityElevenSixTree18Leaf13
import CardinalityElevenSixTree18Leaf14
import CardinalityElevenSixTree18Leaf15
import CardinalityElevenSixTree18Leaf16
import CardinalityElevenSixTree18Leaf17
import CardinalityElevenSixTree18Leaf18
import CardinalityElevenSixTree18Leaf19
import CardinalityElevenSixTree18Leaf20
import CardinalityElevenSixTree18Leaf21
import CardinalityElevenSixTree18Leaf22
import CardinalityElevenSixTree18Leaf23
import CardinalityElevenSixTree18Leaf24

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree18Node11 : ShapeUnsat 11 sixTree18Shape sixTree18Fix11 :=
  .orbit 801 sixTree18Wires11 sixTree18OrbitOK11 sixTree18Node12 sixTree18Node13

private def sixTree18Node10 : ShapeUnsat 11 sixTree18Shape sixTree18Fix10 :=
  .orbit 291 sixTree18Wires10 sixTree18OrbitOK10 sixTree18Node11 sixTree18Node14

private def sixTree18Node9 : ShapeUnsat 11 sixTree18Shape sixTree18Fix9 :=
  .orbit 1792 sixTree18Wires9 sixTree18OrbitOK9 sixTree18Node10 sixTree18Node15

private def sixTree18Node8 : ShapeUnsat 11 sixTree18Shape sixTree18Fix8 :=
  .orbit 112 sixTree18Wires8 sixTree18OrbitOK8 sixTree18Node9 sixTree18Node16

private def sixTree18Node7 : ShapeUnsat 11 sixTree18Shape sixTree18Fix7 :=
  .orbit 352 sixTree18Wires7 sixTree18OrbitOK7 sixTree18Node8 sixTree18Node17

private def sixTree18Node6 : ShapeUnsat 11 sixTree18Shape sixTree18Fix6 :=
  .orbit 97 sixTree18Wires6 sixTree18OrbitOK6 sixTree18Node7 sixTree18Node18

private def sixTree18Node5 : ShapeUnsat 11 sixTree18Shape sixTree18Fix5 :=
  .orbit 7 sixTree18Wires5 sixTree18OrbitOK5 sixTree18Node6 sixTree18Node19

private def sixTree18Node4 : ShapeUnsat 11 sixTree18Shape sixTree18Fix4 :=
  .orbit 800 sixTree18Wires4 sixTree18OrbitOK4 sixTree18Node5 sixTree18Node20

private def sixTree18Node3 : ShapeUnsat 11 sixTree18Shape sixTree18Fix3 :=
  .orbit 769 sixTree18Wires3 sixTree18OrbitOK3 sixTree18Node4 sixTree18Node21

private def sixTree18Node2 : ShapeUnsat 11 sixTree18Shape sixTree18Fix2 :=
  .orbit 35 sixTree18Wires2 sixTree18OrbitOK2 sixTree18Node3 sixTree18Node22

private def sixTree18Node1 : ShapeUnsat 11 sixTree18Shape sixTree18Fix1 :=
  .orbit 259 sixTree18Wires1 sixTree18OrbitOK1 sixTree18Node2 sixTree18Node23

def sixTree18Node0 : ShapeUnsat 11 sixTree18Shape sixTree18Fix0 :=
  .orbit 289 sixTree18Wires0 sixTree18OrbitOK0 sixTree18Node1 sixTree18Node24

theorem cardinalityWeighted_eleven_six_shape_18
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree18Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree18Node0)

#print axioms cardinalityWeighted_eleven_six_shape_18
end UnionClosedBoundary.FiniteMask
