import CardinalityElevenFiveCubeCertLift
import CardinalityElevenNineTree2Orbit0
import CardinalityElevenNineTree2Orbit1
import CardinalityElevenNineTree2Orbit2
import CardinalityElevenNineTree2Orbit3
import CardinalityElevenNineTree2Orbit4
import CardinalityElevenNineTree2Orbit5
import CardinalityElevenNineTree2Orbit6
import CardinalityElevenNineTree2Orbit7
import CardinalityElevenNineTree2Orbit8
import CardinalityElevenNineTree2Leaf9
import CardinalityElevenNineTree2Leaf10
import CardinalityElevenNineTree2Leaf11
import CardinalityElevenNineTree2Leaf12
import CardinalityElevenNineTree2Leaf13
import CardinalityElevenNineTree2Leaf14
import CardinalityElevenNineTree2Leaf15
import CardinalityElevenNineTree2Leaf16
import CardinalityElevenNineTree2Orbit17
import CardinalityElevenNineTree2Orbit18
import CardinalityElevenNineTree2Orbit19
import CardinalityElevenNineTree2Orbit20
import CardinalityElevenNineTree2Leaf21
import CardinalityElevenNineTree2Leaf22
import CardinalityElevenNineTree2Leaf23
import CardinalityElevenNineTree2Leaf24
import CardinalityElevenNineTree2Leaf25
import CardinalityElevenNineTree2Leaf26

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def nineTree2Node20 : ShapeUnsat 11 nineTree2Shape nineTree2Fix20 :=
  .orbit 385 nineTree2Wires20 nineTree2OrbitOK20 nineTree2Node21 nineTree2Node22

private def nineTree2Node19 : ShapeUnsat 11 nineTree2Shape nineTree2Fix19 :=
  .orbit 392 nineTree2Wires19 nineTree2OrbitOK19 nineTree2Node20 nineTree2Node23

private def nineTree2Node18 : ShapeUnsat 11 nineTree2Shape nineTree2Fix18 :=
  .orbit 11 nineTree2Wires18 nineTree2OrbitOK18 nineTree2Node19 nineTree2Node24

private def nineTree2Node17 : ShapeUnsat 11 nineTree2Shape nineTree2Fix17 :=
  .orbit 25 nineTree2Wires17 nineTree2OrbitOK17 nineTree2Node18 nineTree2Node25

private def nineTree2Node8 : ShapeUnsat 11 nineTree2Shape nineTree2Fix8 :=
  .orbit 387 nineTree2Wires8 nineTree2OrbitOK8 nineTree2Node9 nineTree2Node10

private def nineTree2Node7 : ShapeUnsat 11 nineTree2Shape nineTree2Fix7 :=
  .orbit 391 nineTree2Wires7 nineTree2OrbitOK7 nineTree2Node8 nineTree2Node11

private def nineTree2Node6 : ShapeUnsat 11 nineTree2Shape nineTree2Fix6 :=
  .orbit 271 nineTree2Wires6 nineTree2OrbitOK6 nineTree2Node7 nineTree2Node12

private def nineTree2Node5 : ShapeUnsat 11 nineTree2Shape nineTree2Fix5 :=
  .orbit 263 nineTree2Wires5 nineTree2OrbitOK5 nineTree2Node6 nineTree2Node13

private def nineTree2Node4 : ShapeUnsat 11 nineTree2Shape nineTree2Fix4 :=
  .orbit 1408 nineTree2Wires4 nineTree2OrbitOK4 nineTree2Node5 nineTree2Node14

private def nineTree2Node3 : ShapeUnsat 11 nineTree2Shape nineTree2Fix3 :=
  .orbit 1281 nineTree2Wires3 nineTree2OrbitOK3 nineTree2Node4 nineTree2Node15

private def nineTree2Node2 : ShapeUnsat 11 nineTree2Shape nineTree2Fix2 :=
  .orbit 385 nineTree2Wires2 nineTree2OrbitOK2 nineTree2Node3 nineTree2Node16

private def nineTree2Node1 : ShapeUnsat 11 nineTree2Shape nineTree2Fix1 :=
  .orbit 7 nineTree2Wires1 nineTree2OrbitOK1 nineTree2Node2 nineTree2Node17

def nineTree2Node0 : ShapeUnsat 11 nineTree2Shape nineTree2Fix0 :=
  .orbit 259 nineTree2Wires0 nineTree2OrbitOK0 nineTree2Node1 nineTree2Node26

theorem cardinalityWeighted_eleven_nine_shape_2
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=nineTree2Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ nineTree2Node0)

#print axioms cardinalityWeighted_eleven_nine_shape_2
end UnionClosedBoundary.FiniteMask
