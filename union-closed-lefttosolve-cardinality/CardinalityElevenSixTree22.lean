import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree22Orbit0
import CardinalityElevenSixTree22Leaf1
import CardinalityElevenSixTree22Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree22Node0 : ShapeUnsat 11 sixTree22Shape sixTree22Fix0 :=
  .orbit 521 sixTree22Wires0 sixTree22OrbitOK0 sixTree22Node1 sixTree22Node2

theorem cardinalityWeighted_eleven_six_shape_22
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree22Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree22Node0)

#print axioms cardinalityWeighted_eleven_six_shape_22
end UnionClosedBoundary.FiniteMask
