import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree41Orbit0
import CardinalityElevenFiveTree41Orbit1
import CardinalityElevenFiveTree41Orbit2
import CardinalityElevenFiveTree41Orbit3
import CardinalityElevenFiveTree41Orbit4
import CardinalityElevenFiveTree41Orbit5
import CardinalityElevenFiveTree41Orbit6
import CardinalityElevenFiveTree41Orbit7
import CardinalityElevenFiveTree41Orbit8
import CardinalityElevenFiveTree41Leaf9
import CardinalityElevenFiveTree41Leaf10
import CardinalityElevenFiveTree41Leaf11
import CardinalityElevenFiveTree41Leaf12
import CardinalityElevenFiveTree41Leaf13
import CardinalityElevenFiveTree41Leaf14
import CardinalityElevenFiveTree41Leaf15
import CardinalityElevenFiveTree41Leaf16
import CardinalityElevenFiveTree41Leaf17
import CardinalityElevenFiveTree41Leaf18

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree41Node8 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix8 :=
  .orbit 268 fiveTree41Wires8 fiveTree41OrbitOK8 fiveTree41Node9 fiveTree41Node10

private def fiveTree41Node7 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix7 :=
  .orbit 776 fiveTree41Wires7 fiveTree41OrbitOK7 fiveTree41Node8 fiveTree41Node11

private def fiveTree41Node6 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix6 :=
  .orbit 259 fiveTree41Wires6 fiveTree41OrbitOK6 fiveTree41Node7 fiveTree41Node12

private def fiveTree41Node5 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix5 :=
  .orbit 41 fiveTree41Wires5 fiveTree41OrbitOK5 fiveTree41Node6 fiveTree41Node13

private def fiveTree41Node4 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix4 :=
  .orbit 800 fiveTree41Wires4 fiveTree41OrbitOK4 fiveTree41Node5 fiveTree41Node14

private def fiveTree41Node3 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix3 :=
  .orbit 769 fiveTree41Wires3 fiveTree41OrbitOK3 fiveTree41Node4 fiveTree41Node15

private def fiveTree41Node2 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix2 :=
  .orbit 296 fiveTree41Wires2 fiveTree41OrbitOK2 fiveTree41Node3 fiveTree41Node16

private def fiveTree41Node1 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix1 :=
  .orbit 265 fiveTree41Wires1 fiveTree41OrbitOK1 fiveTree41Node2 fiveTree41Node17

def fiveTree41Node0 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix0 :=
  .orbit 289 fiveTree41Wires0 fiveTree41OrbitOK0 fiveTree41Node1 fiveTree41Node18

theorem cardinalityWeighted_eleven_five_shape_41
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree41Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree41Node0)

#print axioms cardinalityWeighted_eleven_five_shape_41
end UnionClosedBoundary.FiniteMask
