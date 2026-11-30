import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree11Orbit0
import CardinalityElevenSevenTree11Orbit1
import CardinalityElevenSevenTree11Orbit2
import CardinalityElevenSevenTree11Orbit3
import CardinalityElevenSevenTree11Orbit4
import CardinalityElevenSevenTree11Orbit5
import CardinalityElevenSevenTree11Orbit6
import CardinalityElevenSevenTree11Orbit7
import CardinalityElevenSevenTree11Leaf8
import CardinalityElevenSevenTree11Leaf9
import CardinalityElevenSevenTree11Leaf10
import CardinalityElevenSevenTree11Leaf11
import CardinalityElevenSevenTree11Leaf12
import CardinalityElevenSevenTree11Leaf13
import CardinalityElevenSevenTree11Leaf14
import CardinalityElevenSevenTree11Leaf15
import CardinalityElevenSevenTree11Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree11Node7 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix7 :=
  .orbit 560 sevenTree11Wires7 sevenTree11OrbitOK7 sevenTree11Node8 sevenTree11Node9

private def sevenTree11Node6 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix6 :=
  .orbit 1537 sevenTree11Wires6 sevenTree11OrbitOK6 sevenTree11Node7 sevenTree11Node10

private def sevenTree11Node5 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix5 :=
  .orbit 161 sevenTree11Wires5 sevenTree11OrbitOK5 sevenTree11Node6 sevenTree11Node11

private def sevenTree11Node4 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix4 :=
  .orbit 7 sevenTree11Wires4 sevenTree11OrbitOK4 sevenTree11Node5 sevenTree11Node12

private def sevenTree11Node3 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix3 :=
  .orbit 49 sevenTree11Wires3 sevenTree11OrbitOK3 sevenTree11Node4 sevenTree11Node13

private def sevenTree11Node2 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix2 :=
  .orbit 515 sevenTree11Wires2 sevenTree11OrbitOK2 sevenTree11Node3 sevenTree11Node14

private def sevenTree11Node1 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix1 :=
  .orbit 35 sevenTree11Wires1 sevenTree11OrbitOK1 sevenTree11Node2 sevenTree11Node15

def sevenTree11Node0 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix0 :=
  .orbit 545 sevenTree11Wires0 sevenTree11OrbitOK0 sevenTree11Node1 sevenTree11Node16

theorem cardinalityWeighted_eleven_seven_shape_11
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree11Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree11Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_11
end UnionClosedBoundary.FiniteMask
