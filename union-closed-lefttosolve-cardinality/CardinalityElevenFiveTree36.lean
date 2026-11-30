import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree36Orbit0
import CardinalityElevenFiveTree36Orbit1
import CardinalityElevenFiveTree36Orbit2
import CardinalityElevenFiveTree36Orbit3
import CardinalityElevenFiveTree36Orbit4
import CardinalityElevenFiveTree36Orbit5
import CardinalityElevenFiveTree36Orbit6
import CardinalityElevenFiveTree36Leaf7
import CardinalityElevenFiveTree36Leaf8
import CardinalityElevenFiveTree36Leaf9
import CardinalityElevenFiveTree36Leaf10
import CardinalityElevenFiveTree36Leaf11
import CardinalityElevenFiveTree36Leaf12
import CardinalityElevenFiveTree36Leaf13
import CardinalityElevenFiveTree36Orbit14
import CardinalityElevenFiveTree36Leaf15
import CardinalityElevenFiveTree36Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree36Node14 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix14 :=
  .orbit 35 fiveTree36Wires14 fiveTree36OrbitOK14 fiveTree36Node15 fiveTree36Node16

private def fiveTree36Node6 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix6 :=
  .orbit 305 fiveTree36Wires6 fiveTree36OrbitOK6 fiveTree36Node7 fiveTree36Node8

private def fiveTree36Node5 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix5 :=
  .orbit 7 fiveTree36Wires5 fiveTree36OrbitOK5 fiveTree36Node6 fiveTree36Node9

private def fiveTree36Node4 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix4 :=
  .orbit 112 fiveTree36Wires4 fiveTree36OrbitOK4 fiveTree36Node5 fiveTree36Node10

private def fiveTree36Node3 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix3 :=
  .orbit 304 fiveTree36Wires3 fiveTree36OrbitOK3 fiveTree36Node4 fiveTree36Node11

private def fiveTree36Node2 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix2 :=
  .orbit 49 fiveTree36Wires2 fiveTree36OrbitOK2 fiveTree36Node3 fiveTree36Node12

private def fiveTree36Node1 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix1 :=
  .orbit 19 fiveTree36Wires1 fiveTree36OrbitOK1 fiveTree36Node2 fiveTree36Node13

def fiveTree36Node0 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix0 :=
  .orbit 273 fiveTree36Wires0 fiveTree36OrbitOK0 fiveTree36Node1 fiveTree36Node14

theorem cardinalityWeighted_eleven_five_shape_36
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree36Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree36Node0)

#print axioms cardinalityWeighted_eleven_five_shape_36
end UnionClosedBoundary.FiniteMask
