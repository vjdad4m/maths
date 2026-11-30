import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree6Orbit0
import CardinalityElevenSevenTree6Orbit1
import CardinalityElevenSevenTree6Orbit2
import CardinalityElevenSevenTree6Orbit3
import CardinalityElevenSevenTree6Orbit4
import CardinalityElevenSevenTree6Orbit5
import CardinalityElevenSevenTree6Orbit6
import CardinalityElevenSevenTree6Orbit7
import CardinalityElevenSevenTree6Leaf8
import CardinalityElevenSevenTree6Leaf9
import CardinalityElevenSevenTree6Leaf10
import CardinalityElevenSevenTree6Leaf11
import CardinalityElevenSevenTree6Leaf12
import CardinalityElevenSevenTree6Leaf13
import CardinalityElevenSevenTree6Leaf14
import CardinalityElevenSevenTree6Orbit15
import CardinalityElevenSevenTree6Orbit16
import CardinalityElevenSevenTree6Leaf17
import CardinalityElevenSevenTree6Leaf18
import CardinalityElevenSevenTree6Leaf19
import CardinalityElevenSevenTree6Orbit20
import CardinalityElevenSevenTree6Leaf21
import CardinalityElevenSevenTree6Leaf22

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree6Node20 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix20 :=
  .orbit 13 sevenTree6Wires20 sevenTree6OrbitOK20 sevenTree6Node21 sevenTree6Node22

private def sevenTree6Node16 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix16 :=
  .orbit 25 sevenTree6Wires16 sevenTree6OrbitOK16 sevenTree6Node17 sevenTree6Node18

private def sevenTree6Node15 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix15 :=
  .orbit 11 sevenTree6Wires15 sevenTree6OrbitOK15 sevenTree6Node16 sevenTree6Node19

private def sevenTree6Node7 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix7 :=
  .orbit 143 sevenTree6Wires7 sevenTree6OrbitOK7 sevenTree6Node8 sevenTree6Node9

private def sevenTree6Node6 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix6 :=
  .orbit 135 sevenTree6Wires6 sevenTree6OrbitOK6 sevenTree6Node7 sevenTree6Node10

private def sevenTree6Node5 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix5 :=
  .orbit 448 sevenTree6Wires5 sevenTree6OrbitOK5 sevenTree6Node6 sevenTree6Node11

private def sevenTree6Node4 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix4 :=
  .orbit 1664 sevenTree6Wires4 sevenTree6OrbitOK4 sevenTree6Node5 sevenTree6Node12

private def sevenTree6Node3 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix3 :=
  .orbit 1537 sevenTree6Wires3 sevenTree6OrbitOK3 sevenTree6Node4 sevenTree6Node13

private def sevenTree6Node2 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix2 :=
  .orbit 385 sevenTree6Wires2 sevenTree6OrbitOK2 sevenTree6Node3 sevenTree6Node14

private def sevenTree6Node1 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix1 :=
  .orbit 7 sevenTree6Wires1 sevenTree6OrbitOK1 sevenTree6Node2 sevenTree6Node15

def sevenTree6Node0 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix0 :=
  .orbit 131 sevenTree6Wires0 sevenTree6OrbitOK0 sevenTree6Node1 sevenTree6Node20

theorem cardinalityWeighted_eleven_seven_shape_6
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree6Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree6Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_6
end UnionClosedBoundary.FiniteMask
