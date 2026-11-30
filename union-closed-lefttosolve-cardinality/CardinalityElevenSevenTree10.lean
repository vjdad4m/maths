import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree10Orbit0
import CardinalityElevenSevenTree10Orbit1
import CardinalityElevenSevenTree10Orbit2
import CardinalityElevenSevenTree10Orbit3
import CardinalityElevenSevenTree10Orbit4
import CardinalityElevenSevenTree10Orbit5
import CardinalityElevenSevenTree10Orbit6
import CardinalityElevenSevenTree10Leaf7
import CardinalityElevenSevenTree10Leaf8
import CardinalityElevenSevenTree10Leaf9
import CardinalityElevenSevenTree10Leaf10
import CardinalityElevenSevenTree10Leaf11
import CardinalityElevenSevenTree10Leaf12
import CardinalityElevenSevenTree10Leaf13
import CardinalityElevenSevenTree10Orbit14
import CardinalityElevenSevenTree10Leaf15
import CardinalityElevenSevenTree10Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree10Node14 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix14 :=
  .orbit 517 sevenTree10Wires14 sevenTree10OrbitOK14 sevenTree10Node15 sevenTree10Node16

private def sevenTree10Node6 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix6 :=
  .orbit 71 sevenTree10Wires6 sevenTree10OrbitOK6 sevenTree10Node7 sevenTree10Node8

private def sevenTree10Node5 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix5 :=
  .orbit 224 sevenTree10Wires5 sevenTree10OrbitOK5 sevenTree10Node6 sevenTree10Node9

private def sevenTree10Node4 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix4 :=
  .orbit 704 sevenTree10Wires4 sevenTree10OrbitOK4 sevenTree10Node5 sevenTree10Node10

private def sevenTree10Node3 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix3 :=
  .orbit 193 sevenTree10Wires3 sevenTree10OrbitOK3 sevenTree10Node4 sevenTree10Node11

private def sevenTree10Node2 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix2 :=
  .orbit 7 sevenTree10Wires2 sevenTree10OrbitOK2 sevenTree10Node3 sevenTree10Node12

private def sevenTree10Node1 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix1 :=
  .orbit 577 sevenTree10Wires1 sevenTree10OrbitOK1 sevenTree10Node2 sevenTree10Node13

def sevenTree10Node0 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix0 :=
  .orbit 67 sevenTree10Wires0 sevenTree10OrbitOK0 sevenTree10Node1 sevenTree10Node14

theorem cardinalityWeighted_eleven_seven_shape_10
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree10Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree10Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_10
end UnionClosedBoundary.FiniteMask
