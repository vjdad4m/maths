import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree24Orbit0
import CardinalityElevenFiveTree24Orbit1
import CardinalityElevenFiveTree24Orbit2
import CardinalityElevenFiveTree24Orbit3
import CardinalityElevenFiveTree24Orbit4
import CardinalityElevenFiveTree24Orbit5
import CardinalityElevenFiveTree24Orbit6
import CardinalityElevenFiveTree24Orbit7
import CardinalityElevenFiveTree24Orbit8
import CardinalityElevenFiveTree24Leaf9
import CardinalityElevenFiveTree24Leaf10
import CardinalityElevenFiveTree24Leaf11
import CardinalityElevenFiveTree24Leaf12
import CardinalityElevenFiveTree24Leaf13
import CardinalityElevenFiveTree24Leaf14
import CardinalityElevenFiveTree24Leaf15
import CardinalityElevenFiveTree24Orbit16
import CardinalityElevenFiveTree24Leaf17
import CardinalityElevenFiveTree24Leaf18
import CardinalityElevenFiveTree24Orbit19
import CardinalityElevenFiveTree24Leaf20
import CardinalityElevenFiveTree24Leaf21
import CardinalityElevenFiveTree24Orbit22
import CardinalityElevenFiveTree24Orbit23
import CardinalityElevenFiveTree24Orbit24
import CardinalityElevenFiveTree24Orbit25
import CardinalityElevenFiveTree24Orbit26
import CardinalityElevenFiveTree24Orbit27
import CardinalityElevenFiveTree24Leaf28
import CardinalityElevenFiveTree24Leaf29
import CardinalityElevenFiveTree24Leaf30
import CardinalityElevenFiveTree24Leaf31
import CardinalityElevenFiveTree24Leaf32
import CardinalityElevenFiveTree24Leaf33
import CardinalityElevenFiveTree24Leaf34

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree24Node27 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix27 :=
  .orbit 76 fiveTree24Wires27 fiveTree24OrbitOK27 fiveTree24Node28 fiveTree24Node29

private def fiveTree24Node26 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix26 :=
  .orbit 37 fiveTree24Wires26 fiveTree24OrbitOK26 fiveTree24Node27 fiveTree24Node30

private def fiveTree24Node25 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix25 :=
  .orbit 196 fiveTree24Wires25 fiveTree24OrbitOK25 fiveTree24Node26 fiveTree24Node31

private def fiveTree24Node24 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix24 :=
  .orbit 193 fiveTree24Wires24 fiveTree24OrbitOK24 fiveTree24Node25 fiveTree24Node32

private def fiveTree24Node23 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix23 :=
  .orbit 97 fiveTree24Wires23 fiveTree24OrbitOK23 fiveTree24Node24 fiveTree24Node33

private def fiveTree24Node22 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix22 :=
  .orbit 69 fiveTree24Wires22 fiveTree24OrbitOK22 fiveTree24Node23 fiveTree24Node34

private def fiveTree24Node19 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix19 :=
  .orbit 162 fiveTree24Wires19 fiveTree24OrbitOK19 fiveTree24Node20 fiveTree24Node21

private def fiveTree24Node16 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix16 :=
  .orbit 224 fiveTree24Wires16 fiveTree24OrbitOK16 fiveTree24Node17 fiveTree24Node18

private def fiveTree24Node8 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix8 :=
  .orbit 227 fiveTree24Wires8 fiveTree24OrbitOK8 fiveTree24Node9 fiveTree24Node10

private def fiveTree24Node7 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix7 :=
  .orbit 103 fiveTree24Wires7 fiveTree24OrbitOK7 fiveTree24Node8 fiveTree24Node11

private def fiveTree24Node6 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix6 :=
  .orbit 99 fiveTree24Wires6 fiveTree24OrbitOK6 fiveTree24Node7 fiveTree24Node12

private def fiveTree24Node5 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix5 :=
  .orbit 1568 fiveTree24Wires5 fiveTree24OrbitOK5 fiveTree24Node6 fiveTree24Node13

private def fiveTree24Node4 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix4 :=
  .orbit 224 fiveTree24Wires4 fiveTree24OrbitOK4 fiveTree24Node5 fiveTree24Node14

private def fiveTree24Node3 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix3 :=
  .orbit 1537 fiveTree24Wires3 fiveTree24OrbitOK3 fiveTree24Node4 fiveTree24Node15

private def fiveTree24Node2 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix2 :=
  .orbit 7 fiveTree24Wires2 fiveTree24OrbitOK2 fiveTree24Node3 fiveTree24Node16

private def fiveTree24Node1 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix1 :=
  .orbit 97 fiveTree24Wires1 fiveTree24OrbitOK1 fiveTree24Node2 fiveTree24Node19

def fiveTree24Node0 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix0 :=
  .orbit 35 fiveTree24Wires0 fiveTree24OrbitOK0 fiveTree24Node1 fiveTree24Node22

theorem cardinalityWeighted_eleven_five_shape_24
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree24Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree24Node0)

#print axioms cardinalityWeighted_eleven_five_shape_24
end UnionClosedBoundary.FiniteMask
