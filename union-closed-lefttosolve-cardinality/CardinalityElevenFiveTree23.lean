import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree23Orbit0
import CardinalityElevenFiveTree23Orbit1
import CardinalityElevenFiveTree23Leaf2
import CardinalityElevenFiveTree23Leaf3
import CardinalityElevenFiveTree23Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree23Node1 : ShapeUnsat 11 fiveTree23Shape fiveTree23Fix1 :=
  .orbit 97 fiveTree23Wires1 fiveTree23OrbitOK1 fiveTree23Node2 fiveTree23Node3

def fiveTree23Node0 : ShapeUnsat 11 fiveTree23Shape fiveTree23Fix0 :=
  .orbit 35 fiveTree23Wires0 fiveTree23OrbitOK0 fiveTree23Node1 fiveTree23Node4

theorem cardinalityWeighted_eleven_five_shape_23
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree23Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree23Node0)

#print axioms cardinalityWeighted_eleven_five_shape_23
end UnionClosedBoundary.FiniteMask
