import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon15Orbit0
import CardinalityElevenFiveNoon15Orbit1
import CardinalityElevenFiveNoon15Orbit2
import CardinalityElevenFiveNoon15Orbit3
import CardinalityElevenFiveNoon15Orbit4
import CardinalityElevenFiveNoon15Orbit5
import CardinalityElevenFiveNoon15Orbit6
import CardinalityElevenFiveNoon15Orbit7
import CardinalityElevenFiveNoon15Orbit8
import CardinalityElevenFiveNoon15Orbit9
import CardinalityElevenFiveNoon15Orbit10
import CardinalityElevenFiveNoon15Orbit11
import CardinalityElevenFiveNoon15Orbit12
import CardinalityElevenFiveNoon15Orbit13
import CardinalityElevenFiveNoon15Leaf14
import CardinalityElevenFiveNoon15Leaf15
import CardinalityElevenFiveNoon15Leaf16
import CardinalityElevenFiveNoon15Leaf17
import CardinalityElevenFiveNoon15Leaf18
import CardinalityElevenFiveNoon15Leaf19
import CardinalityElevenFiveNoon15Leaf20
import CardinalityElevenFiveNoon15Leaf21
import CardinalityElevenFiveNoon15Leaf22
import CardinalityElevenFiveNoon15Leaf23
import CardinalityElevenFiveNoon15Leaf24
import CardinalityElevenFiveNoon15Leaf25
import CardinalityElevenFiveNoon15Orbit26
import CardinalityElevenFiveNoon15Orbit27
import CardinalityElevenFiveNoon15Leaf28
import CardinalityElevenFiveNoon15Leaf29
import CardinalityElevenFiveNoon15Leaf30
import CardinalityElevenFiveNoon15Leaf31
import CardinalityElevenFiveNoon15Leaf32

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon15Node27 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix27 :=
  .orbit 162 fiveNoon15Wires27 fiveNoon15OrbitOK27 fiveNoon15Node28 fiveNoon15Node29

private def fiveNoon15Node26 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix26 :=
  .orbit 416 fiveNoon15Wires26 fiveNoon15OrbitOK26 fiveNoon15Node27 fiveNoon15Node30

private def fiveNoon15Node13 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix13 :=
  .orbit 226 fiveNoon15Wires13 fiveNoon15OrbitOK13 fiveNoon15Node14 fiveNoon15Node15

private def fiveNoon15Node12 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix12 :=
  .orbit 14 fiveNoon15Wires12 fiveNoon15OrbitOK12 fiveNoon15Node13 fiveNoon15Node16

private def fiveNoon15Node11 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix11 :=
  .orbit 13 fiveNoon15Wires11 fiveNoon15OrbitOK11 fiveNoon15Node12 fiveNoon15Node17

private def fiveNoon15Node10 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix10 :=
  .orbit 11 fiveNoon15Wires10 fiveNoon15OrbitOK10 fiveNoon15Node11 fiveNoon15Node18

private def fiveNoon15Node9 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix9 :=
  .orbit 7 fiveNoon15Wires9 fiveNoon15OrbitOK9 fiveNoon15Node10 fiveNoon15Node19

private def fiveNoon15Node8 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix8 :=
  .orbit 41 fiveNoon15Wires8 fiveNoon15OrbitOK8 fiveNoon15Node9 fiveNoon15Node20

private def fiveNoon15Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix7 :=
  .orbit 38 fiveNoon15Wires7 fiveNoon15OrbitOK7 fiveNoon15Node8 fiveNoon15Node21

private def fiveNoon15Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix6 :=
  .orbit 37 fiveNoon15Wires6 fiveNoon15OrbitOK6 fiveNoon15Node7 fiveNoon15Node22

private def fiveNoon15Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix5 :=
  .orbit 35 fiveNoon15Wires5 fiveNoon15OrbitOK5 fiveNoon15Node6 fiveNoon15Node23

private def fiveNoon15Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix4 :=
  .orbit 98 fiveNoon15Wires4 fiveNoon15OrbitOK4 fiveNoon15Node5 fiveNoon15Node24

private def fiveNoon15Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix3 :=
  .orbit 224 fiveNoon15Wires3 fiveNoon15OrbitOK3 fiveNoon15Node4 fiveNoon15Node25

private def fiveNoon15Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix2 :=
  .orbit 109 fiveNoon15Wires2 fiveNoon15OrbitOK2 fiveNoon15Node3 fiveNoon15Node26

private def fiveNoon15Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix1 :=
  .orbit 225 fiveNoon15Wires1 fiveNoon15OrbitOK1 fiveNoon15Node2 fiveNoon15Node31

def fiveNoon15Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon15Fix0 :=
  .orbit 97 fiveNoon15Wires0 fiveNoon15OrbitOK0 fiveNoon15Node1 fiveNoon15Node32

def fiveNoon15Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047}

theorem fiveNoon15Values : ∀ q ∈ fiveNoon15Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon15Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_15
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon15Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon15Values fiveNoon15Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_15
end UnionClosedBoundary.FiniteMask
