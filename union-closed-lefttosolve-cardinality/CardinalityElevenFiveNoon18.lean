import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon18Orbit0
import CardinalityElevenFiveNoon18Orbit1
import CardinalityElevenFiveNoon18Orbit2
import CardinalityElevenFiveNoon18Orbit3
import CardinalityElevenFiveNoon18Orbit4
import CardinalityElevenFiveNoon18Leaf5
import CardinalityElevenFiveNoon18Leaf6
import CardinalityElevenFiveNoon18Leaf7
import CardinalityElevenFiveNoon18Leaf8
import CardinalityElevenFiveNoon18Leaf9
import CardinalityElevenFiveNoon18Leaf10

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon18Node4 : ShapeUnsat 11 fiveCubeShape fiveNoon18Fix4 :=
  .orbit 37 fiveNoon18Wires4 fiveNoon18OrbitOK4 fiveNoon18Node5 fiveNoon18Node6

private def fiveNoon18Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon18Fix3 :=
  .orbit 224 fiveNoon18Wires3 fiveNoon18OrbitOK3 fiveNoon18Node4 fiveNoon18Node7

private def fiveNoon18Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon18Fix2 :=
  .orbit 109 fiveNoon18Wires2 fiveNoon18OrbitOK2 fiveNoon18Node3 fiveNoon18Node8

private def fiveNoon18Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon18Fix1 :=
  .orbit 225 fiveNoon18Wires1 fiveNoon18OrbitOK1 fiveNoon18Node2 fiveNoon18Node9

def fiveNoon18Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon18Fix0 :=
  .orbit 97 fiveNoon18Wires0 fiveNoon18OrbitOK0 fiveNoon18Node1 fiveNoon18Node10

def fiveNoon18Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2039, 2042, 2043, 2045, 2046, 2047}

theorem fiveNoon18Values : ∀ q ∈ fiveNoon18Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon18Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_18
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon18Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon18Values fiveNoon18Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_18
end UnionClosedBoundary.FiniteMask
