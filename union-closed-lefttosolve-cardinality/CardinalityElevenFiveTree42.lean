import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree42Orbit0
import CardinalityElevenFiveTree42Orbit1
import CardinalityElevenFiveTree42Leaf2
import CardinalityElevenFiveTree42Leaf3
import CardinalityElevenFiveTree42Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree42Node1 : ShapeUnsat 11 fiveTree42Shape fiveTree42Fix1 :=
  .orbit 88 fiveTree42Wires1 fiveTree42OrbitOK1 fiveTree42Node2 fiveTree42Node3

def fiveTree42Node0 : ShapeUnsat 11 fiveTree42Shape fiveTree42Fix0 :=
  .orbit 73 fiveTree42Wires0 fiveTree42OrbitOK0 fiveTree42Node1 fiveTree42Node4

theorem cardinalityWeighted_eleven_five_shape_42
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree42Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree42Node0)

#print axioms cardinalityWeighted_eleven_five_shape_42
end UnionClosedBoundary.FiniteMask
