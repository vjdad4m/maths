import CardinalityElevenFiveCubeCertLift
import CardinalityElevenEightTree5Orbit0
import CardinalityElevenEightTree5Orbit1
import CardinalityElevenEightTree5Orbit2
import CardinalityElevenEightTree5Orbit3
import CardinalityElevenEightTree5Orbit4
import CardinalityElevenEightTree5Orbit5
import CardinalityElevenEightTree5Orbit6
import CardinalityElevenEightTree5Leaf7
import CardinalityElevenEightTree5Leaf8
import CardinalityElevenEightTree5Leaf9
import CardinalityElevenEightTree5Leaf10
import CardinalityElevenEightTree5Leaf11
import CardinalityElevenEightTree5Leaf12
import CardinalityElevenEightTree5Leaf13
import CardinalityElevenEightTree5Leaf14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def eightTree5Node6 : ShapeUnsat 11 eightTree5Shape eightTree5Fix6 :=
  .orbit 71 eightTree5Wires6 eightTree5OrbitOK6 eightTree5Node7 eightTree5Node8

private def eightTree5Node5 : ShapeUnsat 11 eightTree5Shape eightTree5Fix5 :=
  .orbit 1344 eightTree5Wires5 eightTree5OrbitOK5 eightTree5Node6 eightTree5Node9

private def eightTree5Node4 : ShapeUnsat 11 eightTree5Shape eightTree5Fix4 :=
  .orbit 352 eightTree5Wires4 eightTree5OrbitOK4 eightTree5Node5 eightTree5Node10

private def eightTree5Node3 : ShapeUnsat 11 eightTree5Shape eightTree5Fix3 :=
  .orbit 7 eightTree5Wires3 eightTree5OrbitOK3 eightTree5Node4 eightTree5Node11

private def eightTree5Node2 : ShapeUnsat 11 eightTree5Shape eightTree5Fix2 :=
  .orbit 321 eightTree5Wires2 eightTree5OrbitOK2 eightTree5Node3 eightTree5Node12

private def eightTree5Node1 : ShapeUnsat 11 eightTree5Shape eightTree5Fix1 :=
  .orbit 97 eightTree5Wires1 eightTree5OrbitOK1 eightTree5Node2 eightTree5Node13

def eightTree5Node0 : ShapeUnsat 11 eightTree5Shape eightTree5Fix0 :=
  .orbit 67 eightTree5Wires0 eightTree5OrbitOK0 eightTree5Node1 eightTree5Node14

theorem cardinalityWeighted_eleven_eight_shape_5
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=eightTree5Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ eightTree5Node0)

#print axioms cardinalityWeighted_eleven_eight_shape_5
end UnionClosedBoundary.FiniteMask
