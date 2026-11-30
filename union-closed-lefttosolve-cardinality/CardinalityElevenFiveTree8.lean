import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree8Orbit0
import CardinalityElevenFiveTree8Leaf1
import CardinalityElevenFiveTree8Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree8Node0 : ShapeUnsat 11 fiveTree8Shape fiveTree8Fix0 :=
  .orbit 259 fiveTree8Wires0 fiveTree8OrbitOK0 fiveTree8Node1 fiveTree8Node2

theorem cardinalityWeighted_eleven_five_shape_8
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree8Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree8Node0)

#print axioms cardinalityWeighted_eleven_five_shape_8
end UnionClosedBoundary.FiniteMask
