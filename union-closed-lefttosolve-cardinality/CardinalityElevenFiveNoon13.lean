import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon13Orbit0
import CardinalityElevenFiveNoon13Orbit1
import CardinalityElevenFiveNoon13Orbit2
import CardinalityElevenFiveNoon13Orbit3
import CardinalityElevenFiveNoon13Orbit4
import CardinalityElevenFiveNoon13Orbit5
import CardinalityElevenFiveNoon13Orbit6
import CardinalityElevenFiveNoon13Orbit7
import CardinalityElevenFiveNoon13Leaf8
import CardinalityElevenFiveNoon13Leaf9
import CardinalityElevenFiveNoon13Leaf10
import CardinalityElevenFiveNoon13Leaf11
import CardinalityElevenFiveNoon13Leaf12
import CardinalityElevenFiveNoon13Leaf13
import CardinalityElevenFiveNoon13Leaf14
import CardinalityElevenFiveNoon13Leaf15
import CardinalityElevenFiveNoon13Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon13Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix7 :=
  .orbit 11 fiveNoon13Wires7 fiveNoon13OrbitOK7 fiveNoon13Node8 fiveNoon13Node9

private def fiveNoon13Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix6 :=
  .orbit 41 fiveNoon13Wires6 fiveNoon13OrbitOK6 fiveNoon13Node7 fiveNoon13Node10

private def fiveNoon13Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix5 :=
  .orbit 38 fiveNoon13Wires5 fiveNoon13OrbitOK5 fiveNoon13Node6 fiveNoon13Node11

private def fiveNoon13Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix4 :=
  .orbit 35 fiveNoon13Wires4 fiveNoon13OrbitOK4 fiveNoon13Node5 fiveNoon13Node12

private def fiveNoon13Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix3 :=
  .orbit 224 fiveNoon13Wires3 fiveNoon13OrbitOK3 fiveNoon13Node4 fiveNoon13Node13

private def fiveNoon13Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix2 :=
  .orbit 109 fiveNoon13Wires2 fiveNoon13OrbitOK2 fiveNoon13Node3 fiveNoon13Node14

private def fiveNoon13Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix1 :=
  .orbit 225 fiveNoon13Wires1 fiveNoon13OrbitOK1 fiveNoon13Node2 fiveNoon13Node15

def fiveNoon13Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon13Fix0 :=
  .orbit 97 fiveNoon13Wires0 fiveNoon13OrbitOK0 fiveNoon13Node1 fiveNoon13Node16

def fiveNoon13Upper : Finset ℕ := {2032, 2033, 2035, 2037, 2038, 2039, 2041, 2043, 2045, 2046, 2047}

theorem fiveNoon13Values : ∀ q ∈ fiveNoon13Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon13Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_13
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon13Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon13Values fiveNoon13Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_13
end UnionClosedBoundary.FiniteMask
