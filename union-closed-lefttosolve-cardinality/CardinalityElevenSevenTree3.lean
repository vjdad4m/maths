import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree3Orbit0
import CardinalityElevenSevenTree3Leaf1
import CardinalityElevenSevenTree3Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree3Node0 : ShapeUnsat 11 sevenTree3Shape sevenTree3Fix0 :=
  .orbit 7 sevenTree3Wires0 sevenTree3OrbitOK0 sevenTree3Node1 sevenTree3Node2

theorem cardinalityWeighted_eleven_seven_shape_3
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree3Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree3Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_3
end UnionClosedBoundary.FiniteMask
