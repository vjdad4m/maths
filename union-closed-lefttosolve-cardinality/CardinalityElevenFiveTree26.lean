import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree26Orbit0
import CardinalityElevenFiveTree26Leaf1
import CardinalityElevenFiveTree26Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree26Node0 : ShapeUnsat 11 fiveTree26Shape fiveTree26Fix0 :=
  .orbit 19 fiveTree26Wires0 fiveTree26OrbitOK0 fiveTree26Node1 fiveTree26Node2

theorem cardinalityWeighted_eleven_five_shape_26
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree26Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree26Node0)

#print axioms cardinalityWeighted_eleven_five_shape_26
end UnionClosedBoundary.FiniteMask
