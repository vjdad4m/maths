import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon19Orbit0
import CardinalityElevenFiveNoon19Orbit1
import CardinalityElevenFiveNoon19Orbit2
import CardinalityElevenFiveNoon19Orbit3
import CardinalityElevenFiveNoon19Orbit4
import CardinalityElevenFiveNoon19Orbit5
import CardinalityElevenFiveNoon19Orbit6
import CardinalityElevenFiveNoon19Orbit7
import CardinalityElevenFiveNoon19Leaf8
import CardinalityElevenFiveNoon19Leaf9
import CardinalityElevenFiveNoon19Leaf10
import CardinalityElevenFiveNoon19Leaf11
import CardinalityElevenFiveNoon19Leaf12
import CardinalityElevenFiveNoon19Leaf13
import CardinalityElevenFiveNoon19Leaf14
import CardinalityElevenFiveNoon19Leaf15
import CardinalityElevenFiveNoon19Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon19Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix7 :=
  .orbit 38 fiveNoon19Wires7 fiveNoon19OrbitOK7 fiveNoon19Node8 fiveNoon19Node9

private def fiveNoon19Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix6 :=
  .orbit 37 fiveNoon19Wires6 fiveNoon19OrbitOK6 fiveNoon19Node7 fiveNoon19Node10

private def fiveNoon19Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix5 :=
  .orbit 35 fiveNoon19Wires5 fiveNoon19OrbitOK5 fiveNoon19Node6 fiveNoon19Node11

private def fiveNoon19Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix4 :=
  .orbit 42 fiveNoon19Wires4 fiveNoon19OrbitOK4 fiveNoon19Node5 fiveNoon19Node12

private def fiveNoon19Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix3 :=
  .orbit 224 fiveNoon19Wires3 fiveNoon19OrbitOK3 fiveNoon19Node4 fiveNoon19Node13

private def fiveNoon19Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix2 :=
  .orbit 109 fiveNoon19Wires2 fiveNoon19OrbitOK2 fiveNoon19Node3 fiveNoon19Node14

private def fiveNoon19Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix1 :=
  .orbit 225 fiveNoon19Wires1 fiveNoon19OrbitOK1 fiveNoon19Node2 fiveNoon19Node15

def fiveNoon19Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon19Fix0 :=
  .orbit 97 fiveNoon19Wires0 fiveNoon19OrbitOK0 fiveNoon19Node1 fiveNoon19Node16

def fiveNoon19Upper : Finset ℕ := {2032, 2033, 2035, 2037, 2038, 2039, 2042, 2043, 2045, 2046, 2047}

theorem fiveNoon19Values : ∀ q ∈ fiveNoon19Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon19Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_19
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon19Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon19Values fiveNoon19Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_19
end UnionClosedBoundary.FiniteMask
