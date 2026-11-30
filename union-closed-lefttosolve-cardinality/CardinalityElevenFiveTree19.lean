import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree19Orbit0
import CardinalityElevenFiveTree19Orbit1
import CardinalityElevenFiveTree19Leaf2
import CardinalityElevenFiveTree19Leaf3
import CardinalityElevenFiveTree19Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree19Node1 : ShapeUnsat 11 fiveTree19Shape fiveTree19Fix1 :=
  .orbit 35 fiveTree19Wires1 fiveTree19OrbitOK1 fiveTree19Node2 fiveTree19Node3

def fiveTree19Node0 : ShapeUnsat 11 fiveTree19Shape fiveTree19Fix0 :=
  .orbit 545 fiveTree19Wires0 fiveTree19OrbitOK0 fiveTree19Node1 fiveTree19Node4

theorem cardinalityWeighted_eleven_five_shape_19
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree19Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree19Node0)

#print axioms cardinalityWeighted_eleven_five_shape_19
end UnionClosedBoundary.FiniteMask
