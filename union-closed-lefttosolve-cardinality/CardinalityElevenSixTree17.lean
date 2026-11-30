import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree17Orbit0
import CardinalityElevenSixTree17Orbit1
import CardinalityElevenSixTree17Orbit2
import CardinalityElevenSixTree17Orbit3
import CardinalityElevenSixTree17Orbit4
import CardinalityElevenSixTree17Orbit5
import CardinalityElevenSixTree17Orbit6
import CardinalityElevenSixTree17Orbit7
import CardinalityElevenSixTree17Orbit8
import CardinalityElevenSixTree17Orbit9
import CardinalityElevenSixTree17Orbit10
import CardinalityElevenSixTree17Orbit11
import CardinalityElevenSixTree17Orbit12
import CardinalityElevenSixTree17Orbit13
import CardinalityElevenSixTree17Leaf14
import CardinalityElevenSixTree17Leaf15
import CardinalityElevenSixTree17Leaf16
import CardinalityElevenSixTree17Leaf17
import CardinalityElevenSixTree17Leaf18
import CardinalityElevenSixTree17Leaf19
import CardinalityElevenSixTree17Leaf20
import CardinalityElevenSixTree17Leaf21
import CardinalityElevenSixTree17Leaf22
import CardinalityElevenSixTree17Leaf23
import CardinalityElevenSixTree17Leaf24
import CardinalityElevenSixTree17Leaf25
import CardinalityElevenSixTree17Leaf26
import CardinalityElevenSixTree17Leaf27
import CardinalityElevenSixTree17Orbit28
import CardinalityElevenSixTree17Orbit29
import CardinalityElevenSixTree17Orbit30
import CardinalityElevenSixTree17Leaf31
import CardinalityElevenSixTree17Leaf32
import CardinalityElevenSixTree17Leaf33
import CardinalityElevenSixTree17Leaf34

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree17Node30 : ShapeUnsat 11 sixTree17Shape sixTree17Fix30 :=
  .orbit 772 sixTree17Wires30 sixTree17OrbitOK30 sixTree17Node31 sixTree17Node32

private def sixTree17Node29 : ShapeUnsat 11 sixTree17Shape sixTree17Fix29 :=
  .orbit 769 sixTree17Wires29 sixTree17OrbitOK29 sixTree17Node30 sixTree17Node33

private def sixTree17Node28 : ShapeUnsat 11 sixTree17Shape sixTree17Fix28 :=
  .orbit 261 sixTree17Wires28 sixTree17OrbitOK28 sixTree17Node29 sixTree17Node34

private def sixTree17Node13 : ShapeUnsat 11 sixTree17Shape sixTree17Fix13 :=
  .orbit 391 sixTree17Wires13 sixTree17OrbitOK13 sixTree17Node14 sixTree17Node15

private def sixTree17Node12 : ShapeUnsat 11 sixTree17Shape sixTree17Fix12 :=
  .orbit 179 sixTree17Wires12 sixTree17OrbitOK12 sixTree17Node13 sixTree17Node16

private def sixTree17Node11 : ShapeUnsat 11 sixTree17Shape sixTree17Fix11 :=
  .orbit 417 sixTree17Wires11 sixTree17OrbitOK11 sixTree17Node12 sixTree17Node17

private def sixTree17Node10 : ShapeUnsat 11 sixTree17Shape sixTree17Fix10 :=
  .orbit 163 sixTree17Wires10 sixTree17OrbitOK10 sixTree17Node11 sixTree17Node18

private def sixTree17Node9 : ShapeUnsat 11 sixTree17Shape sixTree17Fix9 :=
  .orbit 387 sixTree17Wires9 sixTree17OrbitOK9 sixTree17Node10 sixTree17Node19

private def sixTree17Node8 : ShapeUnsat 11 sixTree17Shape sixTree17Fix8 :=
  .orbit 176 sixTree17Wires8 sixTree17OrbitOK8 sixTree17Node9 sixTree17Node20

private def sixTree17Node7 : ShapeUnsat 11 sixTree17Shape sixTree17Fix7 :=
  .orbit 896 sixTree17Wires7 sixTree17OrbitOK7 sixTree17Node8 sixTree17Node21

private def sixTree17Node6 : ShapeUnsat 11 sixTree17Shape sixTree17Fix6 :=
  .orbit 49 sixTree17Wires6 sixTree17OrbitOK6 sixTree17Node7 sixTree17Node22

private def sixTree17Node5 : ShapeUnsat 11 sixTree17Shape sixTree17Fix5 :=
  .orbit 7 sixTree17Wires5 sixTree17OrbitOK5 sixTree17Node6 sixTree17Node23

private def sixTree17Node4 : ShapeUnsat 11 sixTree17Shape sixTree17Fix4 :=
  .orbit 416 sixTree17Wires4 sixTree17OrbitOK4 sixTree17Node5 sixTree17Node24

private def sixTree17Node3 : ShapeUnsat 11 sixTree17Shape sixTree17Fix3 :=
  .orbit 35 sixTree17Wires3 sixTree17OrbitOK3 sixTree17Node4 sixTree17Node25

private def sixTree17Node2 : ShapeUnsat 11 sixTree17Shape sixTree17Fix2 :=
  .orbit 161 sixTree17Wires2 sixTree17OrbitOK2 sixTree17Node3 sixTree17Node26

private def sixTree17Node1 : ShapeUnsat 11 sixTree17Shape sixTree17Fix1 :=
  .orbit 385 sixTree17Wires1 sixTree17OrbitOK1 sixTree17Node2 sixTree17Node27

def sixTree17Node0 : ShapeUnsat 11 sixTree17Shape sixTree17Fix0 :=
  .orbit 131 sixTree17Wires0 sixTree17OrbitOK0 sixTree17Node1 sixTree17Node28

theorem cardinalityWeighted_eleven_six_shape_17
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree17Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree17Node0)

#print axioms cardinalityWeighted_eleven_six_shape_17
end UnionClosedBoundary.FiniteMask
