import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree40Orbit0
import CardinalityElevenFiveTree40Orbit1
import CardinalityElevenFiveTree40Orbit2
import CardinalityElevenFiveTree40Orbit3
import CardinalityElevenFiveTree40Orbit4
import CardinalityElevenFiveTree40Orbit5
import CardinalityElevenFiveTree40Orbit6
import CardinalityElevenFiveTree40Orbit7
import CardinalityElevenFiveTree40Orbit8
import CardinalityElevenFiveTree40Orbit9
import CardinalityElevenFiveTree40Orbit10
import CardinalityElevenFiveTree40Leaf11
import CardinalityElevenFiveTree40Leaf12
import CardinalityElevenFiveTree40Leaf13
import CardinalityElevenFiveTree40Leaf14
import CardinalityElevenFiveTree40Leaf15
import CardinalityElevenFiveTree40Leaf16
import CardinalityElevenFiveTree40Leaf17
import CardinalityElevenFiveTree40Leaf18
import CardinalityElevenFiveTree40Leaf19
import CardinalityElevenFiveTree40Leaf20
import CardinalityElevenFiveTree40Leaf21
import CardinalityElevenFiveTree40Leaf22

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree40Node10 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix10 :=
  .orbit 44 fiveTree40Wires10 fiveTree40OrbitOK10 fiveTree40Node11 fiveTree40Node12

private def fiveTree40Node9 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix9 :=
  .orbit 41 fiveTree40Wires9 fiveTree40OrbitOK9 fiveTree40Node10 fiveTree40Node13

private def fiveTree40Node8 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix8 :=
  .orbit 11 fiveTree40Wires8 fiveTree40OrbitOK8 fiveTree40Node9 fiveTree40Node14

private def fiveTree40Node7 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix7 :=
  .orbit 896 fiveTree40Wires7 fiveTree40OrbitOK7 fiveTree40Node8 fiveTree40Node15

private def fiveTree40Node6 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix6 :=
  .orbit 168 fiveTree40Wires6 fiveTree40OrbitOK6 fiveTree40Node7 fiveTree40Node16

private def fiveTree40Node5 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix5 :=
  .orbit 131 fiveTree40Wires5 fiveTree40OrbitOK5 fiveTree40Node6 fiveTree40Node17

private def fiveTree40Node4 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix4 :=
  .orbit 13 fiveTree40Wires4 fiveTree40OrbitOK4 fiveTree40Node5 fiveTree40Node18

private def fiveTree40Node3 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix3 :=
  .orbit 140 fiveTree40Wires3 fiveTree40OrbitOK3 fiveTree40Node4 fiveTree40Node19

private def fiveTree40Node2 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix2 :=
  .orbit 392 fiveTree40Wires2 fiveTree40OrbitOK2 fiveTree40Node3 fiveTree40Node20

private def fiveTree40Node1 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix1 :=
  .orbit 385 fiveTree40Wires1 fiveTree40OrbitOK1 fiveTree40Node2 fiveTree40Node21

def fiveTree40Node0 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix0 :=
  .orbit 137 fiveTree40Wires0 fiveTree40OrbitOK0 fiveTree40Node1 fiveTree40Node22

theorem cardinalityWeighted_eleven_five_shape_40
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree40Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree40Node0)

#print axioms cardinalityWeighted_eleven_five_shape_40
end UnionClosedBoundary.FiniteMask
