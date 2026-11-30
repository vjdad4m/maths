import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree8Orbit0
import CardinalityElevenSevenTree8Orbit1
import CardinalityElevenSevenTree8Orbit2
import CardinalityElevenSevenTree8Orbit3
import CardinalityElevenSevenTree8Orbit4
import CardinalityElevenSevenTree8Orbit5
import CardinalityElevenSevenTree8Orbit6
import CardinalityElevenSevenTree8Orbit7
import CardinalityElevenSevenTree8Leaf8
import CardinalityElevenSevenTree8Leaf9
import CardinalityElevenSevenTree8Leaf10
import CardinalityElevenSevenTree8Leaf11
import CardinalityElevenSevenTree8Leaf12
import CardinalityElevenSevenTree8Leaf13
import CardinalityElevenSevenTree8Leaf14
import CardinalityElevenSevenTree8Leaf15
import CardinalityElevenSevenTree8Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree8Node7 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix7 :=
  .orbit 71 sevenTree8Wires7 sevenTree8OrbitOK7 sevenTree8Node8 sevenTree8Node9

private def sevenTree8Node6 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix6 :=
  .orbit 1600 sevenTree8Wires6 sevenTree8OrbitOK6 sevenTree8Node7 sevenTree8Node10

private def sevenTree8Node5 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix5 :=
  .orbit 352 sevenTree8Wires5 sevenTree8OrbitOK5 sevenTree8Node6 sevenTree8Node11

private def sevenTree8Node4 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix4 :=
  .orbit 1537 sevenTree8Wires4 sevenTree8OrbitOK4 sevenTree8Node5 sevenTree8Node12

private def sevenTree8Node3 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix3 :=
  .orbit 321 sevenTree8Wires3 sevenTree8OrbitOK3 sevenTree8Node4 sevenTree8Node13

private def sevenTree8Node2 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix2 :=
  .orbit 97 sevenTree8Wires2 sevenTree8OrbitOK2 sevenTree8Node3 sevenTree8Node14

private def sevenTree8Node1 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix1 :=
  .orbit 7 sevenTree8Wires1 sevenTree8OrbitOK1 sevenTree8Node2 sevenTree8Node15

def sevenTree8Node0 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix0 :=
  .orbit 67 sevenTree8Wires0 sevenTree8OrbitOK0 sevenTree8Node1 sevenTree8Node16

theorem cardinalityWeighted_eleven_seven_shape_8
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree8Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree8Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_8
end UnionClosedBoundary.FiniteMask
