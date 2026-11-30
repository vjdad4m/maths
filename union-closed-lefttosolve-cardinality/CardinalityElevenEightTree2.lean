import CardinalityElevenFiveCubeCertLift
import CardinalityElevenEightTree2Orbit0
import CardinalityElevenEightTree2Orbit1
import CardinalityElevenEightTree2Orbit2
import CardinalityElevenEightTree2Orbit3
import CardinalityElevenEightTree2Orbit4
import CardinalityElevenEightTree2Orbit5
import CardinalityElevenEightTree2Orbit6
import CardinalityElevenEightTree2Orbit7
import CardinalityElevenEightTree2Orbit8
import CardinalityElevenEightTree2Leaf9
import CardinalityElevenEightTree2Leaf10
import CardinalityElevenEightTree2Leaf11
import CardinalityElevenEightTree2Leaf12
import CardinalityElevenEightTree2Orbit13
import CardinalityElevenEightTree2Leaf14
import CardinalityElevenEightTree2Leaf15
import CardinalityElevenEightTree2Leaf16
import CardinalityElevenEightTree2Leaf17
import CardinalityElevenEightTree2Leaf18
import CardinalityElevenEightTree2Leaf19
import CardinalityElevenEightTree2Orbit20
import CardinalityElevenEightTree2Orbit21
import CardinalityElevenEightTree2Orbit22
import CardinalityElevenEightTree2Orbit23
import CardinalityElevenEightTree2Orbit24
import CardinalityElevenEightTree2Orbit25
import CardinalityElevenEightTree2Leaf26
import CardinalityElevenEightTree2Leaf27
import CardinalityElevenEightTree2Leaf28
import CardinalityElevenEightTree2Leaf29
import CardinalityElevenEightTree2Leaf30
import CardinalityElevenEightTree2Leaf31
import CardinalityElevenEightTree2Leaf32

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def eightTree2Node25 : ShapeUnsat 11 eightTree2Shape eightTree2Fix25 :=
  .orbit 1544 eightTree2Wires25 eightTree2OrbitOK25 eightTree2Node26 eightTree2Node27

private def eightTree2Node24 : ShapeUnsat 11 eightTree2Shape eightTree2Fix24 :=
  .orbit 56 eightTree2Wires24 eightTree2OrbitOK24 eightTree2Node25 eightTree2Node28

private def eightTree2Node23 : ShapeUnsat 11 eightTree2Shape eightTree2Fix23 :=
  .orbit 280 eightTree2Wires23 eightTree2OrbitOK23 eightTree2Node24 eightTree2Node29

private def eightTree2Node22 : ShapeUnsat 11 eightTree2Shape eightTree2Fix22 :=
  .orbit 265 eightTree2Wires22 eightTree2OrbitOK22 eightTree2Node23 eightTree2Node30

private def eightTree2Node21 : ShapeUnsat 11 eightTree2Shape eightTree2Fix21 :=
  .orbit 11 eightTree2Wires21 eightTree2OrbitOK21 eightTree2Node22 eightTree2Node31

private def eightTree2Node20 : ShapeUnsat 11 eightTree2Shape eightTree2Fix20 :=
  .orbit 25 eightTree2Wires20 eightTree2OrbitOK20 eightTree2Node21 eightTree2Node32

private def eightTree2Node13 : ShapeUnsat 11 eightTree2Shape eightTree2Fix13 :=
  .orbit 51 eightTree2Wires13 eightTree2OrbitOK13 eightTree2Node14 eightTree2Node15

private def eightTree2Node8 : ShapeUnsat 11 eightTree2Shape eightTree2Fix8 :=
  .orbit 391 eightTree2Wires8 eightTree2OrbitOK8 eightTree2Node9 eightTree2Node10

private def eightTree2Node7 : ShapeUnsat 11 eightTree2Shape eightTree2Fix7 :=
  .orbit 271 eightTree2Wires7 eightTree2OrbitOK7 eightTree2Node8 eightTree2Node11

private def eightTree2Node6 : ShapeUnsat 11 eightTree2Shape eightTree2Fix6 :=
  .orbit 263 eightTree2Wires6 eightTree2OrbitOK6 eightTree2Node7 eightTree2Node12

private def eightTree2Node5 : ShapeUnsat 11 eightTree2Shape eightTree2Fix5 :=
  .orbit 15 eightTree2Wires5 eightTree2OrbitOK5 eightTree2Node6 eightTree2Node13

private def eightTree2Node4 : ShapeUnsat 11 eightTree2Shape eightTree2Fix4 :=
  .orbit 1792 eightTree2Wires4 eightTree2OrbitOK4 eightTree2Node5 eightTree2Node16

private def eightTree2Node3 : ShapeUnsat 11 eightTree2Shape eightTree2Fix3 :=
  .orbit 1537 eightTree2Wires3 eightTree2OrbitOK3 eightTree2Node4 eightTree2Node17

private def eightTree2Node2 : ShapeUnsat 11 eightTree2Shape eightTree2Fix2 :=
  .orbit 385 eightTree2Wires2 eightTree2OrbitOK2 eightTree2Node3 eightTree2Node18

private def eightTree2Node1 : ShapeUnsat 11 eightTree2Shape eightTree2Fix1 :=
  .orbit 259 eightTree2Wires1 eightTree2OrbitOK1 eightTree2Node2 eightTree2Node19

def eightTree2Node0 : ShapeUnsat 11 eightTree2Shape eightTree2Fix0 :=
  .orbit 7 eightTree2Wires0 eightTree2OrbitOK0 eightTree2Node1 eightTree2Node20

theorem cardinalityWeighted_eleven_eight_shape_2
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=eightTree2Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ eightTree2Node0)

#print axioms cardinalityWeighted_eleven_eight_shape_2
end UnionClosedBoundary.FiniteMask
