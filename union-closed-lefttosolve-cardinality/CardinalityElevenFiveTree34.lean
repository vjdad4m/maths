import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree34Orbit0
import CardinalityElevenFiveTree34Orbit1
import CardinalityElevenFiveTree34Orbit2
import CardinalityElevenFiveTree34Leaf3
import CardinalityElevenFiveTree34Leaf4
import CardinalityElevenFiveTree34Leaf5
import CardinalityElevenFiveTree34Leaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree34Node2 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix2 :=
  .orbit 49 fiveTree34Wires2 fiveTree34OrbitOK2 fiveTree34Node3 fiveTree34Node4

private def fiveTree34Node1 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix1 :=
  .orbit 145 fiveTree34Wires1 fiveTree34OrbitOK1 fiveTree34Node2 fiveTree34Node5

def fiveTree34Node0 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix0 :=
  .orbit 19 fiveTree34Wires0 fiveTree34OrbitOK0 fiveTree34Node1 fiveTree34Node6

theorem cardinalityWeighted_eleven_five_shape_34
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree34Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree34Node0)

#print axioms cardinalityWeighted_eleven_five_shape_34
end UnionClosedBoundary.FiniteMask
