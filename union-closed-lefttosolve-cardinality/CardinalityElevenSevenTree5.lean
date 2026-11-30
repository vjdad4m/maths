import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree5Orbit0
import CardinalityElevenSevenTree5Orbit1
import CardinalityElevenSevenTree5Leaf2
import CardinalityElevenSevenTree5Leaf3
import CardinalityElevenSevenTree5Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree5Node1 : ShapeUnsat 11 sevenTree5Shape sevenTree5Fix1 :=
  .orbit 131 sevenTree5Wires1 sevenTree5OrbitOK1 sevenTree5Node2 sevenTree5Node3

def sevenTree5Node0 : ShapeUnsat 11 sevenTree5Shape sevenTree5Fix0 :=
  .orbit 7 sevenTree5Wires0 sevenTree5OrbitOK0 sevenTree5Node1 sevenTree5Node4

theorem cardinalityWeighted_eleven_seven_shape_5
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree5Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree5Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_5
end UnionClosedBoundary.FiniteMask
