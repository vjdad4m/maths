import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon25Orbit0
import CardinalityElevenFiveNoon25Orbit1
import CardinalityElevenFiveNoon25Orbit2
import CardinalityElevenFiveNoon25Orbit3
import CardinalityElevenFiveNoon25Orbit4
import CardinalityElevenFiveNoon25Orbit5
import CardinalityElevenFiveNoon25Orbit6
import CardinalityElevenFiveNoon25Orbit7
import CardinalityElevenFiveNoon25Orbit8
import CardinalityElevenFiveNoon25Leaf9
import CardinalityElevenFiveNoon25Leaf10
import CardinalityElevenFiveNoon25Leaf11
import CardinalityElevenFiveNoon25Leaf12
import CardinalityElevenFiveNoon25Leaf13
import CardinalityElevenFiveNoon25Leaf14
import CardinalityElevenFiveNoon25Leaf15
import CardinalityElevenFiveNoon25Leaf16
import CardinalityElevenFiveNoon25Orbit17
import CardinalityElevenFiveNoon25Orbit18
import CardinalityElevenFiveNoon25Leaf19
import CardinalityElevenFiveNoon25Leaf20
import CardinalityElevenFiveNoon25Leaf21
import CardinalityElevenFiveNoon25Leaf22

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon25Node18 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix18 :=
  .orbit 800 fiveNoon25Wires18 fiveNoon25OrbitOK18 fiveNoon25Node19 fiveNoon25Node20

private def fiveNoon25Node17 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix17 :=
  .orbit 109 fiveNoon25Wires17 fiveNoon25OrbitOK17 fiveNoon25Node18 fiveNoon25Node21

private def fiveNoon25Node8 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix8 :=
  .orbit 7 fiveNoon25Wires8 fiveNoon25OrbitOK8 fiveNoon25Node9 fiveNoon25Node10

private def fiveNoon25Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix7 :=
  .orbit 13 fiveNoon25Wires7 fiveNoon25OrbitOK7 fiveNoon25Node8 fiveNoon25Node11

private def fiveNoon25Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix6 :=
  .orbit 44 fiveNoon25Wires6 fiveNoon25OrbitOK6 fiveNoon25Node7 fiveNoon25Node12

private def fiveNoon25Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix5 :=
  .orbit 35 fiveNoon25Wires5 fiveNoon25OrbitOK5 fiveNoon25Node6 fiveNoon25Node13

private def fiveNoon25Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix4 :=
  .orbit 37 fiveNoon25Wires4 fiveNoon25OrbitOK4 fiveNoon25Node5 fiveNoon25Node14

private def fiveNoon25Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix3 :=
  .orbit 224 fiveNoon25Wires3 fiveNoon25OrbitOK3 fiveNoon25Node4 fiveNoon25Node15

private def fiveNoon25Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix2 :=
  .orbit 109 fiveNoon25Wires2 fiveNoon25OrbitOK2 fiveNoon25Node3 fiveNoon25Node16

private def fiveNoon25Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix1 :=
  .orbit 225 fiveNoon25Wires1 fiveNoon25OrbitOK1 fiveNoon25Node2 fiveNoon25Node17

def fiveNoon25Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon25Fix0 :=
  .orbit 97 fiveNoon25Wires0 fiveNoon25OrbitOK0 fiveNoon25Node1 fiveNoon25Node22

def fiveNoon25Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2043, 2044, 2045, 2046, 2047}

theorem fiveNoon25Values : ∀ q ∈ fiveNoon25Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon25Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_25
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon25Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon25Values fiveNoon25Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_25
end UnionClosedBoundary.FiniteMask
