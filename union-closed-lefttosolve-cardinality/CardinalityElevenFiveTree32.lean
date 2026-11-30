import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree32Orbit0
import CardinalityElevenFiveTree32Orbit1
import CardinalityElevenFiveTree32Orbit2
import CardinalityElevenFiveTree32Orbit3
import CardinalityElevenFiveTree32Orbit4
import CardinalityElevenFiveTree32Orbit5
import CardinalityElevenFiveTree32Orbit6
import CardinalityElevenFiveTree32Orbit7
import CardinalityElevenFiveTree32Orbit8
import CardinalityElevenFiveTree32Leaf9
import CardinalityElevenFiveTree32Leaf10
import CardinalityElevenFiveTree32Leaf11
import CardinalityElevenFiveTree32Leaf12
import CardinalityElevenFiveTree32Leaf13
import CardinalityElevenFiveTree32Leaf14
import CardinalityElevenFiveTree32Leaf15
import CardinalityElevenFiveTree32Leaf16
import CardinalityElevenFiveTree32Leaf17
import CardinalityElevenFiveTree32Leaf18

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree32Node8 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix8 :=
  .orbit 1600 fiveTree32Wires8 fiveTree32OrbitOK8 fiveTree32Node9 fiveTree32Node10

private def fiveTree32Node7 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix7 :=
  .orbit 208 fiveTree32Wires7 fiveTree32OrbitOK7 fiveTree32Node8 fiveTree32Node11

private def fiveTree32Node6 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix6 :=
  .orbit 1537 fiveTree32Wires6 fiveTree32OrbitOK6 fiveTree32Node7 fiveTree32Node12

private def fiveTree32Node5 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix5 :=
  .orbit 88 fiveTree32Wires5 fiveTree32OrbitOK5 fiveTree32Node6 fiveTree32Node13

private def fiveTree32Node4 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix4 :=
  .orbit 25 fiveTree32Wires4 fiveTree32OrbitOK4 fiveTree32Node5 fiveTree32Node14

private def fiveTree32Node3 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix3 :=
  .orbit 19 fiveTree32Wires3 fiveTree32OrbitOK3 fiveTree32Node4 fiveTree32Node15

private def fiveTree32Node2 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix2 :=
  .orbit 81 fiveTree32Wires2 fiveTree32OrbitOK2 fiveTree32Node3 fiveTree32Node16

private def fiveTree32Node1 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix1 :=
  .orbit 193 fiveTree32Wires1 fiveTree32OrbitOK1 fiveTree32Node2 fiveTree32Node17

def fiveTree32Node0 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix0 :=
  .orbit 67 fiveTree32Wires0 fiveTree32OrbitOK0 fiveTree32Node1 fiveTree32Node18

theorem cardinalityWeighted_eleven_five_shape_32
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree32Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree32Node0)

#print axioms cardinalityWeighted_eleven_five_shape_32
end UnionClosedBoundary.FiniteMask
