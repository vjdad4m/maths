import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon9Orbit0
import CardinalityElevenFiveNoon9Orbit1
import CardinalityElevenFiveNoon9Orbit2
import CardinalityElevenFiveNoon9Orbit3
import CardinalityElevenFiveNoon9Leaf4
import CardinalityElevenFiveNoon9Leaf5
import CardinalityElevenFiveNoon9Leaf6
import CardinalityElevenFiveNoon9Leaf7
import CardinalityElevenFiveNoon9Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon9Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon9Fix3 :=
  .orbit 224 fiveNoon9Wires3 fiveNoon9OrbitOK3 fiveNoon9Node4 fiveNoon9Node5

private def fiveNoon9Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon9Fix2 :=
  .orbit 109 fiveNoon9Wires2 fiveNoon9OrbitOK2 fiveNoon9Node3 fiveNoon9Node6

private def fiveNoon9Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon9Fix1 :=
  .orbit 225 fiveNoon9Wires1 fiveNoon9OrbitOK1 fiveNoon9Node2 fiveNoon9Node7

def fiveNoon9Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon9Fix0 :=
  .orbit 97 fiveNoon9Wires0 fiveNoon9OrbitOK0 fiveNoon9Node1 fiveNoon9Node8

def fiveNoon9Upper : Finset ℕ := {2032, 2033, 2034, 2035, 2037, 2038, 2039, 2043, 2045, 2046, 2047}

theorem fiveNoon9Values : ∀ q ∈ fiveNoon9Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon9Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_9
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon9Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon9Values fiveNoon9Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_9
end UnionClosedBoundary.FiniteMask
