import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon12Orbit0
import CardinalityElevenFiveNoon12Orbit1
import CardinalityElevenFiveNoon12Orbit2
import CardinalityElevenFiveNoon12Orbit3
import CardinalityElevenFiveNoon12Orbit4
import CardinalityElevenFiveNoon12Orbit5
import CardinalityElevenFiveNoon12Orbit6
import CardinalityElevenFiveNoon12Orbit7
import CardinalityElevenFiveNoon12Leaf8
import CardinalityElevenFiveNoon12Leaf9
import CardinalityElevenFiveNoon12Leaf10
import CardinalityElevenFiveNoon12Leaf11
import CardinalityElevenFiveNoon12Leaf12
import CardinalityElevenFiveNoon12Leaf13
import CardinalityElevenFiveNoon12Leaf14
import CardinalityElevenFiveNoon12Leaf15
import CardinalityElevenFiveNoon12Leaf16

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon12Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix7 :=
  .orbit 7 fiveNoon12Wires7 fiveNoon12OrbitOK7 fiveNoon12Node8 fiveNoon12Node9

private def fiveNoon12Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix6 :=
  .orbit 35 fiveNoon12Wires6 fiveNoon12OrbitOK6 fiveNoon12Node7 fiveNoon12Node10

private def fiveNoon12Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix5 :=
  .orbit 37 fiveNoon12Wires5 fiveNoon12OrbitOK5 fiveNoon12Node6 fiveNoon12Node11

private def fiveNoon12Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix4 :=
  .orbit 98 fiveNoon12Wires4 fiveNoon12OrbitOK4 fiveNoon12Node5 fiveNoon12Node12

private def fiveNoon12Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix3 :=
  .orbit 224 fiveNoon12Wires3 fiveNoon12OrbitOK3 fiveNoon12Node4 fiveNoon12Node13

private def fiveNoon12Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix2 :=
  .orbit 109 fiveNoon12Wires2 fiveNoon12OrbitOK2 fiveNoon12Node3 fiveNoon12Node14

private def fiveNoon12Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix1 :=
  .orbit 225 fiveNoon12Wires1 fiveNoon12OrbitOK1 fiveNoon12Node2 fiveNoon12Node15

def fiveNoon12Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon12Fix0 :=
  .orbit 97 fiveNoon12Wires0 fiveNoon12OrbitOK0 fiveNoon12Node1 fiveNoon12Node16

def fiveNoon12Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2039, 2041, 2043, 2045, 2046, 2047}

theorem fiveNoon12Values : ∀ q ∈ fiveNoon12Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon12Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_12
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon12Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon12Values fiveNoon12Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_12
end UnionClosedBoundary.FiniteMask
