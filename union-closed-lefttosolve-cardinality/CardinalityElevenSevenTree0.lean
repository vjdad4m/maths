import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree0Orbit0
import CardinalityElevenSevenTree0Orbit1
import CardinalityElevenSevenTree0Orbit2
import CardinalityElevenSevenTree0Orbit3
import CardinalityElevenSevenTree0Leaf4
import CardinalityElevenSevenTree0Leaf5
import CardinalityElevenSevenTree0Orbit6
import CardinalityElevenSevenTree0Leaf7
import CardinalityElevenSevenTree0Leaf8
import CardinalityElevenSevenTree0Leaf9
import CardinalityElevenSevenTree0Orbit10
import CardinalityElevenSevenTree0Orbit11
import CardinalityElevenSevenTree0Orbit12
import CardinalityElevenSevenTree0Orbit13
import CardinalityElevenSevenTree0Leaf14
import CardinalityElevenSevenTree0Leaf15
import CardinalityElevenSevenTree0Leaf16
import CardinalityElevenSevenTree0Leaf17
import CardinalityElevenSevenTree0Leaf18

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree0Node13 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix13 :=
  .orbit 385 sevenTree0Wires13 sevenTree0OrbitOK13 sevenTree0Node14 sevenTree0Node15

private def sevenTree0Node12 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix12 :=
  .orbit 392 sevenTree0Wires12 sevenTree0OrbitOK12 sevenTree0Node13 sevenTree0Node16

private def sevenTree0Node11 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix11 :=
  .orbit 11 sevenTree0Wires11 sevenTree0OrbitOK11 sevenTree0Node12 sevenTree0Node17

private def sevenTree0Node10 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix10 :=
  .orbit 25 sevenTree0Wires10 sevenTree0OrbitOK10 sevenTree0Node11 sevenTree0Node18

private def sevenTree0Node6 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix6 :=
  .orbit 27 sevenTree0Wires6 sevenTree0OrbitOK6 sevenTree0Node7 sevenTree0Node8

private def sevenTree0Node3 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix3 :=
  .orbit 387 sevenTree0Wires3 sevenTree0OrbitOK3 sevenTree0Node4 sevenTree0Node5

private def sevenTree0Node2 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix2 :=
  .orbit 391 sevenTree0Wires2 sevenTree0OrbitOK2 sevenTree0Node3 sevenTree0Node6

private def sevenTree0Node1 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix1 :=
  .orbit 385 sevenTree0Wires1 sevenTree0OrbitOK1 sevenTree0Node2 sevenTree0Node9

def sevenTree0Node0 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix0 :=
  .orbit 7 sevenTree0Wires0 sevenTree0OrbitOK0 sevenTree0Node1 sevenTree0Node10

theorem cardinalityWeighted_eleven_seven_shape_0
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree0Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree0Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_0
end UnionClosedBoundary.FiniteMask
