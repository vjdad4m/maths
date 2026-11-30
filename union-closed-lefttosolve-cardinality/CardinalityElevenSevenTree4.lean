import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree4Orbit0
import CardinalityElevenSevenTree4Orbit1
import CardinalityElevenSevenTree4Orbit2
import CardinalityElevenSevenTree4Orbit3
import CardinalityElevenSevenTree4Leaf4
import CardinalityElevenSevenTree4Leaf5
import CardinalityElevenSevenTree4Leaf6
import CardinalityElevenSevenTree4Leaf7
import CardinalityElevenSevenTree4Leaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree4Node3 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix3 :=
  .orbit 193 sevenTree4Wires3 sevenTree4OrbitOK3 sevenTree4Node4 sevenTree4Node5

private def sevenTree4Node2 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix2 :=
  .orbit 1027 sevenTree4Wires2 sevenTree4OrbitOK2 sevenTree4Node3 sevenTree4Node6

private def sevenTree4Node1 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix1 :=
  .orbit 131 sevenTree4Wires1 sevenTree4OrbitOK1 sevenTree4Node2 sevenTree4Node7

def sevenTree4Node0 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix0 :=
  .orbit 7 sevenTree4Wires0 sevenTree4OrbitOK0 sevenTree4Node1 sevenTree4Node8

theorem cardinalityWeighted_eleven_seven_shape_4
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree4Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree4Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_4
end UnionClosedBoundary.FiniteMask
