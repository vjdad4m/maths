import CardinalityElevenFiveCubeCertLift
import CardinalityElevenEightTree4Orbit0
import CardinalityElevenEightTree4Orbit1
import CardinalityElevenEightTree4Orbit2
import CardinalityElevenEightTree4Orbit3
import CardinalityElevenEightTree4Orbit4
import CardinalityElevenEightTree4Orbit5
import CardinalityElevenEightTree4Orbit6
import CardinalityElevenEightTree4Orbit7
import CardinalityElevenEightTree4Orbit8
import CardinalityElevenEightTree4Orbit9
import CardinalityElevenEightTree4Orbit10
import CardinalityElevenEightTree4Orbit11
import CardinalityElevenEightTree4Leaf12
import CardinalityElevenEightTree4Leaf13
import CardinalityElevenEightTree4Leaf14
import CardinalityElevenEightTree4Leaf15
import CardinalityElevenEightTree4Leaf16
import CardinalityElevenEightTree4Leaf17
import CardinalityElevenEightTree4Leaf18
import CardinalityElevenEightTree4Leaf19
import CardinalityElevenEightTree4Leaf20
import CardinalityElevenEightTree4Leaf21
import CardinalityElevenEightTree4Leaf22
import CardinalityElevenEightTree4Orbit23
import CardinalityElevenEightTree4Orbit24
import CardinalityElevenEightTree4Orbit25
import CardinalityElevenEightTree4Orbit26
import CardinalityElevenEightTree4Leaf27
import CardinalityElevenEightTree4Leaf28
import CardinalityElevenEightTree4Leaf29
import CardinalityElevenEightTree4Leaf30
import CardinalityElevenEightTree4Leaf31
import CardinalityElevenEightTree4Orbit32
import CardinalityElevenEightTree4Leaf33
import CardinalityElevenEightTree4Leaf34

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def eightTree4Node32 : ShapeUnsat 11 eightTree4Shape eightTree4Fix32 :=
  .orbit 13 eightTree4Wires32 eightTree4OrbitOK32 eightTree4Node33 eightTree4Node34

private def eightTree4Node26 : ShapeUnsat 11 eightTree4Shape eightTree4Fix26 :=
  .orbit 641 eightTree4Wires26 eightTree4OrbitOK26 eightTree4Node27 eightTree4Node28

private def eightTree4Node25 : ShapeUnsat 11 eightTree4Shape eightTree4Fix25 :=
  .orbit 137 eightTree4Wires25 eightTree4OrbitOK25 eightTree4Node26 eightTree4Node29

private def eightTree4Node24 : ShapeUnsat 11 eightTree4Shape eightTree4Fix24 :=
  .orbit 25 eightTree4Wires24 eightTree4OrbitOK24 eightTree4Node25 eightTree4Node30

private def eightTree4Node23 : ShapeUnsat 11 eightTree4Shape eightTree4Fix23 :=
  .orbit 11 eightTree4Wires23 eightTree4OrbitOK23 eightTree4Node24 eightTree4Node31

private def eightTree4Node11 : ShapeUnsat 11 eightTree4Shape eightTree4Fix11 :=
  .orbit 527 eightTree4Wires11 eightTree4OrbitOK11 eightTree4Node12 eightTree4Node13

private def eightTree4Node10 : ShapeUnsat 11 eightTree4Shape eightTree4Fix10 :=
  .orbit 643 eightTree4Wires10 eightTree4OrbitOK10 eightTree4Node11 eightTree4Node14

private def eightTree4Node9 : ShapeUnsat 11 eightTree4Shape eightTree4Fix9 :=
  .orbit 519 eightTree4Wires9 eightTree4OrbitOK9 eightTree4Node10 eightTree4Node15

private def eightTree4Node8 : ShapeUnsat 11 eightTree4Shape eightTree4Fix8 :=
  .orbit 1792 eightTree4Wires8 eightTree4OrbitOK8 eightTree4Node9 eightTree4Node16

private def eightTree4Node7 : ShapeUnsat 11 eightTree4Shape eightTree4Fix7 :=
  .orbit 1664 eightTree4Wires7 eightTree4OrbitOK7 eightTree4Node8 eightTree4Node17

private def eightTree4Node6 : ShapeUnsat 11 eightTree4Shape eightTree4Fix6 :=
  .orbit 704 eightTree4Wires6 eightTree4OrbitOK6 eightTree4Node7 eightTree4Node18

private def eightTree4Node5 : ShapeUnsat 11 eightTree4Shape eightTree4Fix5 :=
  .orbit 1537 eightTree4Wires5 eightTree4OrbitOK5 eightTree4Node6 eightTree4Node19

private def eightTree4Node4 : ShapeUnsat 11 eightTree4Shape eightTree4Fix4 :=
  .orbit 193 eightTree4Wires4 eightTree4OrbitOK4 eightTree4Node5 eightTree4Node20

private def eightTree4Node3 : ShapeUnsat 11 eightTree4Shape eightTree4Fix3 :=
  .orbit 641 eightTree4Wires3 eightTree4OrbitOK3 eightTree4Node4 eightTree4Node21

private def eightTree4Node2 : ShapeUnsat 11 eightTree4Shape eightTree4Fix2 :=
  .orbit 131 eightTree4Wires2 eightTree4OrbitOK2 eightTree4Node3 eightTree4Node22

private def eightTree4Node1 : ShapeUnsat 11 eightTree4Shape eightTree4Fix1 :=
  .orbit 7 eightTree4Wires1 eightTree4OrbitOK1 eightTree4Node2 eightTree4Node23

def eightTree4Node0 : ShapeUnsat 11 eightTree4Shape eightTree4Fix0 :=
  .orbit 515 eightTree4Wires0 eightTree4OrbitOK0 eightTree4Node1 eightTree4Node32

theorem cardinalityWeighted_eleven_eight_shape_4
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=eightTree4Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ eightTree4Node0)

#print axioms cardinalityWeighted_eleven_eight_shape_4
end UnionClosedBoundary.FiniteMask
