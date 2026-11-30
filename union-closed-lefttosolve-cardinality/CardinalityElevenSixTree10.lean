import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree10Orbit0
import CardinalityElevenSixTree10Orbit1
import CardinalityElevenSixTree10Leaf2
import CardinalityElevenSixTree10Leaf3
import CardinalityElevenSixTree10Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree10Node1 : ShapeUnsat 11 sixTree10Shape sixTree10Fix1 :=
  .orbit 7 sixTree10Wires1 sixTree10OrbitOK1 sixTree10Node2 sixTree10Node3

def sixTree10Node0 : ShapeUnsat 11 sixTree10Shape sixTree10Fix0 :=
  .orbit 67 sixTree10Wires0 sixTree10OrbitOK0 sixTree10Node1 sixTree10Node4

theorem cardinalityWeighted_eleven_six_shape_10
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree10Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree10Node0)

#print axioms cardinalityWeighted_eleven_six_shape_10
end UnionClosedBoundary.FiniteMask
