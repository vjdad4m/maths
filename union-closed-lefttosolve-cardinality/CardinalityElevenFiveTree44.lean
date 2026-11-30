import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree44Orbit0
import CardinalityElevenFiveTree44Leaf1
import CardinalityElevenFiveTree44Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree44Node0 : ShapeUnsat 11 fiveTree44Shape fiveTree44Fix0 :=
  .orbit 261 fiveTree44Wires0 fiveTree44OrbitOK0 fiveTree44Node1 fiveTree44Node2

theorem cardinalityWeighted_eleven_five_shape_44
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree44Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree44Node0)

#print axioms cardinalityWeighted_eleven_five_shape_44
end UnionClosedBoundary.FiniteMask
