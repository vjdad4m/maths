import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree22Orbit0
import CardinalityElevenFiveTree22Orbit1
import CardinalityElevenFiveTree22Orbit2
import CardinalityElevenFiveTree22Leaf3
import CardinalityElevenFiveTree22Leaf4
import CardinalityElevenFiveTree22Leaf5
import CardinalityElevenFiveTree22Leaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree22Node2 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix2 :=
  .orbit 1057 fiveTree22Wires2 fiveTree22OrbitOK2 fiveTree22Node3 fiveTree22Node4

private def fiveTree22Node1 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix1 :=
  .orbit 97 fiveTree22Wires1 fiveTree22OrbitOK1 fiveTree22Node2 fiveTree22Node5

def fiveTree22Node0 : ShapeUnsat 11 fiveTree22Shape fiveTree22Fix0 :=
  .orbit 35 fiveTree22Wires0 fiveTree22OrbitOK0 fiveTree22Node1 fiveTree22Node6

theorem cardinalityWeighted_eleven_five_shape_22
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree22Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree22Node0)

#print axioms cardinalityWeighted_eleven_five_shape_22
end UnionClosedBoundary.FiniteMask
