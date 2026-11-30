import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree0Orbit0
import CardinalityElevenFiveTree0Orbit1
import CardinalityElevenFiveTree0Orbit2
import CardinalityElevenFiveTree0Leaf3
import CardinalityElevenFiveTree0Leaf4
import CardinalityElevenFiveTree0Leaf5
import CardinalityElevenFiveTree0Leaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree0Node2 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix2 :=
  .orbit 99 fiveTree0Wires2 fiveTree0OrbitOK2 fiveTree0Node3 fiveTree0Node4

private def fiveTree0Node1 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix1 :=
  .orbit 7 fiveTree0Wires1 fiveTree0OrbitOK1 fiveTree0Node2 fiveTree0Node5

def fiveTree0Node0 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix0 :=
  .orbit 97 fiveTree0Wires0 fiveTree0OrbitOK0 fiveTree0Node1 fiveTree0Node6

theorem cardinalityWeighted_eleven_five_shape_0
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree0Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree0Node0)

#print axioms cardinalityWeighted_eleven_five_shape_0
end UnionClosedBoundary.FiniteMask
