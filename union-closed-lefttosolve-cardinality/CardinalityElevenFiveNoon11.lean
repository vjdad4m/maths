import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon11Orbit0
import CardinalityElevenFiveNoon11Orbit1
import CardinalityElevenFiveNoon11Orbit2
import CardinalityElevenFiveNoon11Orbit3
import CardinalityElevenFiveNoon11Leaf4
import CardinalityElevenFiveNoon11Leaf5
import CardinalityElevenFiveNoon11Leaf6
import CardinalityElevenFiveNoon11Leaf7
import CardinalityElevenFiveNoon11Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon11Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon11Fix3 :=
  .orbit 35 fiveNoon11Wires3 fiveNoon11OrbitOK3 fiveNoon11Node4 fiveNoon11Node5

private def fiveNoon11Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon11Fix2 :=
  .orbit 109 fiveNoon11Wires2 fiveNoon11OrbitOK2 fiveNoon11Node3 fiveNoon11Node6

private def fiveNoon11Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon11Fix1 :=
  .orbit 225 fiveNoon11Wires1 fiveNoon11OrbitOK1 fiveNoon11Node2 fiveNoon11Node7

def fiveNoon11Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon11Fix0 :=
  .orbit 97 fiveNoon11Wires0 fiveNoon11OrbitOK0 fiveNoon11Node1 fiveNoon11Node8

def fiveNoon11Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2043, 2045, 2046, 2047}

theorem fiveNoon11Values : ∀ q ∈ fiveNoon11Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon11Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_11
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon11Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon11Values fiveNoon11Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_11
end UnionClosedBoundary.FiniteMask
