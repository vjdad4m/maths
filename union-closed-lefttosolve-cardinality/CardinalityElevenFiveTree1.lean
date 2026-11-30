import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree1Orbit0
import CardinalityElevenFiveTree1Orbit1
import CardinalityElevenFiveTree1Leaf2
import CardinalityElevenFiveTree1Leaf3
import CardinalityElevenFiveTree1Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree1Node1 : ShapeUnsat 11 fiveTree1Shape fiveTree1Fix1 :=
  .orbit 7 fiveTree1Wires1 fiveTree1OrbitOK1 fiveTree1Node2 fiveTree1Node3

def fiveTree1Node0 : ShapeUnsat 11 fiveTree1Shape fiveTree1Fix0 :=
  .orbit 515 fiveTree1Wires0 fiveTree1OrbitOK0 fiveTree1Node1 fiveTree1Node4

theorem cardinalityWeighted_eleven_five_shape_1
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree1Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree1Node0)

#print axioms cardinalityWeighted_eleven_five_shape_1
end UnionClosedBoundary.FiniteMask
