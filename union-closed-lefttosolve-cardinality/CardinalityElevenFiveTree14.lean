import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree14Orbit0
import CardinalityElevenFiveTree14Orbit1
import CardinalityElevenFiveTree14Orbit2
import CardinalityElevenFiveTree14Leaf3
import CardinalityElevenFiveTree14Leaf4
import CardinalityElevenFiveTree14Leaf5
import CardinalityElevenFiveTree14Leaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree14Node2 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix2 :=
  .orbit 769 fiveTree14Wires2 fiveTree14OrbitOK2 fiveTree14Node3 fiveTree14Node4

private def fiveTree14Node1 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix1 :=
  .orbit 289 fiveTree14Wires1 fiveTree14OrbitOK1 fiveTree14Node2 fiveTree14Node5

def fiveTree14Node0 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix0 :=
  .orbit 259 fiveTree14Wires0 fiveTree14OrbitOK0 fiveTree14Node1 fiveTree14Node6

theorem cardinalityWeighted_eleven_five_shape_14
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree14Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree14Node0)

#print axioms cardinalityWeighted_eleven_five_shape_14
end UnionClosedBoundary.FiniteMask
