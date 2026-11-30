import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon20Orbit0
import CardinalityElevenFiveNoon20Orbit1
import CardinalityElevenFiveNoon20Orbit2
import CardinalityElevenFiveNoon20Orbit3
import CardinalityElevenFiveNoon20Orbit4
import CardinalityElevenFiveNoon20Orbit5
import CardinalityElevenFiveNoon20Orbit6
import CardinalityElevenFiveNoon20Orbit7
import CardinalityElevenFiveNoon20Orbit8
import CardinalityElevenFiveNoon20Leaf9
import CardinalityElevenFiveNoon20Leaf10
import CardinalityElevenFiveNoon20Leaf11
import CardinalityElevenFiveNoon20Leaf12
import CardinalityElevenFiveNoon20Leaf13
import CardinalityElevenFiveNoon20Leaf14
import CardinalityElevenFiveNoon20Leaf15
import CardinalityElevenFiveNoon20Orbit16
import CardinalityElevenFiveNoon20Orbit17
import CardinalityElevenFiveNoon20Leaf18
import CardinalityElevenFiveNoon20Leaf19
import CardinalityElevenFiveNoon20Leaf20
import CardinalityElevenFiveNoon20Leaf21
import CardinalityElevenFiveNoon20Leaf22

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon20Node17 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix17 :=
  .orbit 133 fiveNoon20Wires17 fiveNoon20OrbitOK17 fiveNoon20Node18 fiveNoon20Node19

private def fiveNoon20Node16 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix16 :=
  .orbit 416 fiveNoon20Wires16 fiveNoon20OrbitOK16 fiveNoon20Node17 fiveNoon20Node20

private def fiveNoon20Node8 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix8 :=
  .orbit 229 fiveNoon20Wires8 fiveNoon20OrbitOK8 fiveNoon20Node9 fiveNoon20Node10

private def fiveNoon20Node7 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix7 :=
  .orbit 13 fiveNoon20Wires7 fiveNoon20OrbitOK7 fiveNoon20Node8 fiveNoon20Node11

private def fiveNoon20Node6 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix6 :=
  .orbit 7 fiveNoon20Wires6 fiveNoon20OrbitOK6 fiveNoon20Node7 fiveNoon20Node12

private def fiveNoon20Node5 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix5 :=
  .orbit 35 fiveNoon20Wires5 fiveNoon20OrbitOK5 fiveNoon20Node6 fiveNoon20Node13

private def fiveNoon20Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix4 :=
  .orbit 224 fiveNoon20Wires4 fiveNoon20OrbitOK4 fiveNoon20Node5 fiveNoon20Node14

private def fiveNoon20Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix3 :=
  .orbit 37 fiveNoon20Wires3 fiveNoon20OrbitOK3 fiveNoon20Node4 fiveNoon20Node15

private def fiveNoon20Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix2 :=
  .orbit 109 fiveNoon20Wires2 fiveNoon20OrbitOK2 fiveNoon20Node3 fiveNoon20Node16

private def fiveNoon20Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix1 :=
  .orbit 225 fiveNoon20Wires1 fiveNoon20OrbitOK1 fiveNoon20Node2 fiveNoon20Node21

def fiveNoon20Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon20Fix0 :=
  .orbit 97 fiveNoon20Wires0 fiveNoon20OrbitOK0 fiveNoon20Node1 fiveNoon20Node22

def fiveNoon20Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2041, 2042, 2043, 2045, 2046, 2047}

theorem fiveNoon20Values : ∀ q ∈ fiveNoon20Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon20Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_20
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon20Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon20Values fiveNoon20Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_20
end UnionClosedBoundary.FiniteMask
