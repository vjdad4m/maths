import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree33Orbit0
import CardinalityElevenFiveTree33Orbit1
import CardinalityElevenFiveTree33Orbit2
import CardinalityElevenFiveTree33Orbit3
import CardinalityElevenFiveTree33Orbit4
import CardinalityElevenFiveTree33Orbit5
import CardinalityElevenFiveTree33Orbit6
import CardinalityElevenFiveTree33Orbit7
import CardinalityElevenFiveTree33Orbit8
import CardinalityElevenFiveTree33Orbit9
import CardinalityElevenFiveTree33Orbit10
import CardinalityElevenFiveTree33Leaf11
import CardinalityElevenFiveTree33Leaf12
import CardinalityElevenFiveTree33Leaf13
import CardinalityElevenFiveTree33Leaf14
import CardinalityElevenFiveTree33Leaf15
import CardinalityElevenFiveTree33Leaf16
import CardinalityElevenFiveTree33Leaf17
import CardinalityElevenFiveTree33Leaf18
import CardinalityElevenFiveTree33Leaf19
import CardinalityElevenFiveTree33Leaf20
import CardinalityElevenFiveTree33Orbit21
import CardinalityElevenFiveTree33Orbit22
import CardinalityElevenFiveTree33Orbit23
import CardinalityElevenFiveTree33Leaf24
import CardinalityElevenFiveTree33Leaf25
import CardinalityElevenFiveTree33Leaf26
import CardinalityElevenFiveTree33Leaf27
import CardinalityElevenFiveTree33Orbit28
import CardinalityElevenFiveTree33Orbit29
import CardinalityElevenFiveTree33Orbit30
import CardinalityElevenFiveTree33Orbit31
import CardinalityElevenFiveTree33Orbit32
import CardinalityElevenFiveTree33Leaf33
import CardinalityElevenFiveTree33Leaf34
import CardinalityElevenFiveTree33Leaf35
import CardinalityElevenFiveTree33Leaf36
import CardinalityElevenFiveTree33Leaf37
import CardinalityElevenFiveTree33Leaf38

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree33Node32 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix32 :=
  .orbit 82 fiveTree33Wires32 fiveTree33OrbitOK32 fiveTree33Node33 fiveTree33Node34

private def fiveTree33Node31 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix31 :=
  .orbit 274 fiveTree33Wires31 fiveTree33OrbitOK31 fiveTree33Node32 fiveTree33Node35

private def fiveTree33Node30 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix30 :=
  .orbit 832 fiveTree33Wires30 fiveTree33OrbitOK30 fiveTree33Node31 fiveTree33Node36

private def fiveTree33Node29 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix29 :=
  .orbit 770 fiveTree33Wires29 fiveTree33OrbitOK29 fiveTree33Node30 fiveTree33Node37

private def fiveTree33Node28 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix28 :=
  .orbit 322 fiveTree33Wires28 fiveTree33OrbitOK28 fiveTree33Node29 fiveTree33Node38

private def fiveTree33Node23 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix23 :=
  .orbit 148 fiveTree33Wires23 fiveTree33OrbitOK23 fiveTree33Node24 fiveTree33Node25

private def fiveTree33Node22 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix22 :=
  .orbit 400 fiveTree33Wires22 fiveTree33OrbitOK22 fiveTree33Node23 fiveTree33Node26

private def fiveTree33Node21 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix21 :=
  .orbit 133 fiveTree33Wires21 fiveTree33OrbitOK21 fiveTree33Node22 fiveTree33Node27

private def fiveTree33Node10 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix10 :=
  .orbit 195 fiveTree33Wires10 fiveTree33OrbitOK10 fiveTree33Node11 fiveTree33Node12

private def fiveTree33Node9 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix9 :=
  .orbit 449 fiveTree33Wires9 fiveTree33OrbitOK9 fiveTree33Node10 fiveTree33Node13

private def fiveTree33Node8 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix8 :=
  .orbit 7 fiveTree33Wires8 fiveTree33OrbitOK8 fiveTree33Node9 fiveTree33Node14

private def fiveTree33Node7 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix7 :=
  .orbit 25 fiveTree33Wires7 fiveTree33OrbitOK7 fiveTree33Node8 fiveTree33Node15

private def fiveTree33Node6 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix6 :=
  .orbit 19 fiveTree33Wires6 fiveTree33OrbitOK6 fiveTree33Node7 fiveTree33Node16

private def fiveTree33Node5 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix5 :=
  .orbit 88 fiveTree33Wires5 fiveTree33OrbitOK5 fiveTree33Node6 fiveTree33Node17

private def fiveTree33Node4 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix4 :=
  .orbit 208 fiveTree33Wires4 fiveTree33OrbitOK4 fiveTree33Node5 fiveTree33Node18

private def fiveTree33Node3 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix3 :=
  .orbit 448 fiveTree33Wires3 fiveTree33OrbitOK3 fiveTree33Node4 fiveTree33Node19

private def fiveTree33Node2 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix2 :=
  .orbit 81 fiveTree33Wires2 fiveTree33OrbitOK2 fiveTree33Node3 fiveTree33Node20

private def fiveTree33Node1 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix1 :=
  .orbit 67 fiveTree33Wires1 fiveTree33OrbitOK1 fiveTree33Node2 fiveTree33Node21

def fiveTree33Node0 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix0 :=
  .orbit 193 fiveTree33Wires0 fiveTree33OrbitOK0 fiveTree33Node1 fiveTree33Node28

theorem cardinalityWeighted_eleven_five_shape_33
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree33Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree33Node0)

#print axioms cardinalityWeighted_eleven_five_shape_33
end UnionClosedBoundary.FiniteMask
