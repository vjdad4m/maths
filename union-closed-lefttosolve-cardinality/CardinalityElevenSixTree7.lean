import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree7Orbit0
import CardinalityElevenSixTree7Orbit1
import CardinalityElevenSixTree7Leaf2
import CardinalityElevenSixTree7Leaf3
import CardinalityElevenSixTree7Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree7Node1 : ShapeUnsat 11 sixTree7Shape sixTree7Fix1 :=
  .orbit 7 sixTree7Wires1 sixTree7OrbitOK1 sixTree7Node2 sixTree7Node3

def sixTree7Node0 : ShapeUnsat 11 sixTree7Shape sixTree7Fix0 :=
  .orbit 515 sixTree7Wires0 sixTree7OrbitOK0 sixTree7Node1 sixTree7Node4

theorem cardinalityWeighted_eleven_six_shape_7
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree7Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree7Node0)

#print axioms cardinalityWeighted_eleven_six_shape_7
end UnionClosedBoundary.FiniteMask
