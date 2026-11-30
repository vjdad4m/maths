import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree9Orbit0
import CardinalityElevenSevenTree9Orbit1
import CardinalityElevenSevenTree9Orbit2
import CardinalityElevenSevenTree9Orbit3
import CardinalityElevenSevenTree9Orbit4
import CardinalityElevenSevenTree9Orbit5
import CardinalityElevenSevenTree9Orbit6
import CardinalityElevenSevenTree9Orbit7
import CardinalityElevenSevenTree9Orbit8
import CardinalityElevenSevenTree9Orbit9
import CardinalityElevenSevenTree9Orbit10
import CardinalityElevenSevenTree9Orbit11
import CardinalityElevenSevenTree9Leaf12
import CardinalityElevenSevenTree9Leaf13
import CardinalityElevenSevenTree9Leaf14
import CardinalityElevenSevenTree9Leaf15
import CardinalityElevenSevenTree9Leaf16
import CardinalityElevenSevenTree9Leaf17
import CardinalityElevenSevenTree9Leaf18
import CardinalityElevenSevenTree9Leaf19
import CardinalityElevenSevenTree9Leaf20
import CardinalityElevenSevenTree9Leaf21
import CardinalityElevenSevenTree9Leaf22
import CardinalityElevenSevenTree9Leaf23
import CardinalityElevenSevenTree9Orbit24
import CardinalityElevenSevenTree9Orbit25
import CardinalityElevenSevenTree9Leaf26
import CardinalityElevenSevenTree9Leaf27
import CardinalityElevenSevenTree9Leaf28

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree9Node25 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix25 :=
  .orbit 13 sevenTree9Wires25 sevenTree9OrbitOK25 sevenTree9Node26 sevenTree9Node27

private def sevenTree9Node24 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix24 :=
  .orbit 517 sevenTree9Wires24 sevenTree9OrbitOK24 sevenTree9Node25 sevenTree9Node28

private def sevenTree9Node11 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix11 :=
  .orbit 771 sevenTree9Wires11 sevenTree9OrbitOK11 sevenTree9Node12 sevenTree9Node13

private def sevenTree9Node10 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix10 :=
  .orbit 323 sevenTree9Wires10 sevenTree9OrbitOK10 sevenTree9Node11 sevenTree9Node14

private def sevenTree9Node9 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix9 :=
  .orbit 263 sevenTree9Wires9 sevenTree9OrbitOK9 sevenTree9Node10 sevenTree9Node15

private def sevenTree9Node8 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix8 :=
  .orbit 1792 sevenTree9Wires8 sevenTree9OrbitOK8 sevenTree9Node9 sevenTree9Node16

private def sevenTree9Node7 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix7 :=
  .orbit 832 sevenTree9Wires7 sevenTree9OrbitOK7 sevenTree9Node8 sevenTree9Node17

private def sevenTree9Node6 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix6 :=
  .orbit 352 sevenTree9Wires6 sevenTree9OrbitOK6 sevenTree9Node7 sevenTree9Node18

private def sevenTree9Node5 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix5 :=
  .orbit 97 sevenTree9Wires5 sevenTree9OrbitOK5 sevenTree9Node6 sevenTree9Node19

private def sevenTree9Node4 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix4 :=
  .orbit 67 sevenTree9Wires4 sevenTree9OrbitOK4 sevenTree9Node5 sevenTree9Node20

private def sevenTree9Node3 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix3 :=
  .orbit 7 sevenTree9Wires3 sevenTree9OrbitOK3 sevenTree9Node4 sevenTree9Node21

private def sevenTree9Node2 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix2 :=
  .orbit 321 sevenTree9Wires2 sevenTree9OrbitOK2 sevenTree9Node3 sevenTree9Node22

private def sevenTree9Node1 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix1 :=
  .orbit 769 sevenTree9Wires1 sevenTree9OrbitOK1 sevenTree9Node2 sevenTree9Node23

def sevenTree9Node0 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix0 :=
  .orbit 259 sevenTree9Wires0 sevenTree9OrbitOK0 sevenTree9Node1 sevenTree9Node24

theorem cardinalityWeighted_eleven_seven_shape_9
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree9Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree9Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_9
end UnionClosedBoundary.FiniteMask
