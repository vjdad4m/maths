import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree18Orbit0
import CardinalityElevenFiveTree18Orbit1
import CardinalityElevenFiveTree18Orbit2
import CardinalityElevenFiveTree18Orbit3
import CardinalityElevenFiveTree18Orbit4
import CardinalityElevenFiveTree18Leaf5
import CardinalityElevenFiveTree18Leaf6
import CardinalityElevenFiveTree18Leaf7
import CardinalityElevenFiveTree18Leaf8
import CardinalityElevenFiveTree18Leaf9
import CardinalityElevenFiveTree18Leaf10

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree18Node4 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix4 :=
  .orbit 416 fiveTree18Wires4 fiveTree18OrbitOK4 fiveTree18Node5 fiveTree18Node6

private def fiveTree18Node3 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix3 :=
  .orbit 97 fiveTree18Wires3 fiveTree18OrbitOK3 fiveTree18Node4 fiveTree18Node7

private def fiveTree18Node2 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix2 :=
  .orbit 7 fiveTree18Wires2 fiveTree18OrbitOK2 fiveTree18Node3 fiveTree18Node8

private def fiveTree18Node1 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix1 :=
  .orbit 385 fiveTree18Wires1 fiveTree18OrbitOK1 fiveTree18Node2 fiveTree18Node9

def fiveTree18Node0 : ShapeUnsat 11 fiveTree18Shape fiveTree18Fix0 :=
  .orbit 35 fiveTree18Wires0 fiveTree18OrbitOK0 fiveTree18Node1 fiveTree18Node10

theorem cardinalityWeighted_eleven_five_shape_18
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree18Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree18Node0)

#print axioms cardinalityWeighted_eleven_five_shape_18
end UnionClosedBoundary.FiniteMask
