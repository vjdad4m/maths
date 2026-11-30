import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree35Orbit0
import CardinalityElevenFiveTree35Orbit1
import CardinalityElevenFiveTree35Orbit2
import CardinalityElevenFiveTree35Orbit3
import CardinalityElevenFiveTree35Orbit4
import CardinalityElevenFiveTree35Orbit5
import CardinalityElevenFiveTree35Orbit6
import CardinalityElevenFiveTree35Orbit7
import CardinalityElevenFiveTree35Orbit8
import CardinalityElevenFiveTree35Orbit9
import CardinalityElevenFiveTree35Orbit10
import CardinalityElevenFiveTree35Orbit11
import CardinalityElevenFiveTree35Leaf12
import CardinalityElevenFiveTree35Leaf13
import CardinalityElevenFiveTree35Leaf14
import CardinalityElevenFiveTree35Leaf15
import CardinalityElevenFiveTree35Leaf16
import CardinalityElevenFiveTree35Leaf17
import CardinalityElevenFiveTree35Leaf18
import CardinalityElevenFiveTree35Leaf19
import CardinalityElevenFiveTree35Leaf20
import CardinalityElevenFiveTree35Leaf21
import CardinalityElevenFiveTree35Leaf22
import CardinalityElevenFiveTree35Leaf23
import CardinalityElevenFiveTree35Orbit24
import CardinalityElevenFiveTree35Orbit25
import CardinalityElevenFiveTree35Leaf26
import CardinalityElevenFiveTree35Leaf27
import CardinalityElevenFiveTree35Leaf28

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree35Node25 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix25 :=
  .orbit 274 fiveTree35Wires25 fiveTree35OrbitOK25 fiveTree35Node26 fiveTree35Node27

private def fiveTree35Node24 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix24 :=
  .orbit 259 fiveTree35Wires24 fiveTree35OrbitOK24 fiveTree35Node25 fiveTree35Node28

private def fiveTree35Node11 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix11 :=
  .orbit 147 fiveTree35Wires11 fiveTree35OrbitOK11 fiveTree35Node12 fiveTree35Node13

private def fiveTree35Node10 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix10 :=
  .orbit 401 fiveTree35Wires10 fiveTree35OrbitOK10 fiveTree35Node11 fiveTree35Node14

private def fiveTree35Node9 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix9 :=
  .orbit 56 fiveTree35Wires9 fiveTree35OrbitOK9 fiveTree35Node10 fiveTree35Node15

private def fiveTree35Node8 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix8 :=
  .orbit 7 fiveTree35Wires8 fiveTree35OrbitOK8 fiveTree35Node9 fiveTree35Node16

private def fiveTree35Node7 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix7 :=
  .orbit 49 fiveTree35Wires7 fiveTree35OrbitOK7 fiveTree35Node8 fiveTree35Node17

private def fiveTree35Node6 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix6 :=
  .orbit 176 fiveTree35Wires6 fiveTree35OrbitOK6 fiveTree35Node7 fiveTree35Node18

private def fiveTree35Node5 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix5 :=
  .orbit 896 fiveTree35Wires5 fiveTree35OrbitOK5 fiveTree35Node6 fiveTree35Node19

private def fiveTree35Node4 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix4 :=
  .orbit 19 fiveTree35Wires4 fiveTree35OrbitOK4 fiveTree35Node5 fiveTree35Node20

private def fiveTree35Node3 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix3 :=
  .orbit 400 fiveTree35Wires3 fiveTree35OrbitOK3 fiveTree35Node4 fiveTree35Node21

private def fiveTree35Node2 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix2 :=
  .orbit 131 fiveTree35Wires2 fiveTree35OrbitOK2 fiveTree35Node3 fiveTree35Node22

private def fiveTree35Node1 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix1 :=
  .orbit 385 fiveTree35Wires1 fiveTree35OrbitOK1 fiveTree35Node2 fiveTree35Node23

def fiveTree35Node0 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix0 :=
  .orbit 145 fiveTree35Wires0 fiveTree35OrbitOK0 fiveTree35Node1 fiveTree35Node24

theorem cardinalityWeighted_eleven_five_shape_35
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree35Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree35Node0)

#print axioms cardinalityWeighted_eleven_five_shape_35
end UnionClosedBoundary.FiniteMask
