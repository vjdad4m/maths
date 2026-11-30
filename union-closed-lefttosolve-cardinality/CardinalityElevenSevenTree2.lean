import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree2Orbit0
import CardinalityElevenSevenTree2Leaf1
import CardinalityElevenSevenTree2Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree2Node0 : ShapeUnsat 11 sevenTree2Shape sevenTree2Fix0 :=
  .orbit 7 sevenTree2Wires0 sevenTree2OrbitOK0 sevenTree2Node1 sevenTree2Node2

theorem cardinalityWeighted_eleven_seven_shape_2
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree2Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree2Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_2
end UnionClosedBoundary.FiniteMask
