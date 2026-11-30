import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveNoon10Orbit0
import CardinalityElevenFiveNoon10Orbit1
import CardinalityElevenFiveNoon10Orbit2
import CardinalityElevenFiveNoon10Orbit3
import CardinalityElevenFiveNoon10Leaf4
import CardinalityElevenFiveNoon10Leaf5
import CardinalityElevenFiveNoon10Leaf6
import CardinalityElevenFiveNoon10Leaf7
import CardinalityElevenFiveNoon10Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveNoon10Node3 : ShapeUnsat 11 fiveCubeShape fiveNoon10Fix3 :=
  .orbit 35 fiveNoon10Wires3 fiveNoon10OrbitOK3 fiveNoon10Node4 fiveNoon10Node5

private def fiveNoon10Node2 : ShapeUnsat 11 fiveCubeShape fiveNoon10Fix2 :=
  .orbit 109 fiveNoon10Wires2 fiveNoon10OrbitOK2 fiveNoon10Node3 fiveNoon10Node6

private def fiveNoon10Node1 : ShapeUnsat 11 fiveCubeShape fiveNoon10Fix1 :=
  .orbit 225 fiveNoon10Wires1 fiveNoon10OrbitOK1 fiveNoon10Node2 fiveNoon10Node7

def fiveNoon10Node0 : ShapeUnsat 11 fiveCubeShape fiveNoon10Fix0 :=
  .orbit 97 fiveNoon10Wires0 fiveNoon10OrbitOK0 fiveNoon10Node1 fiveNoon10Node8

def fiveNoon10Upper : Finset ℕ := {2033, 2034, 2035, 2036, 2037, 2038, 2039, 2043, 2045, 2046, 2047}

theorem fiveNoon10Values : ∀ q ∈ fiveNoon10Fix0, q.1.testBit 4=true ∧ (q.1∈fiveNoon10Upper ↔ q.2=true) := by decide +kernel

theorem cardinalityWeighted_eleven_five_canonical_noon_10
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (hp : p∈fiveCubePermutations)
    (pattern : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)
      = fiveNoon10Upper) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_eleven_five_cube_of_cert E hsub hu hmin sh p hp
    _ pattern _ fiveNoon10Values fiveNoon10Node0

#print axioms cardinalityWeighted_eleven_five_canonical_noon_10
end UnionClosedBoundary.FiniteMask
