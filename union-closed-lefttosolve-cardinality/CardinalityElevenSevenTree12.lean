import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSevenTree12Orbit0
import CardinalityElevenSevenTree12Orbit1
import CardinalityElevenSevenTree12Leaf2
import CardinalityElevenSevenTree12Leaf3
import CardinalityElevenSevenTree12Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sevenTree12Node1 : ShapeUnsat 11 sevenTree12Shape sevenTree12Fix1 :=
  .orbit 19 sevenTree12Wires1 sevenTree12OrbitOK1 sevenTree12Node2 sevenTree12Node3

def sevenTree12Node0 : ShapeUnsat 11 sevenTree12Shape sevenTree12Fix0 :=
  .orbit 81 sevenTree12Wires0 sevenTree12OrbitOK0 sevenTree12Node1 sevenTree12Node4

theorem cardinalityWeighted_eleven_seven_shape_12
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sevenTree12Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sevenTree12Node0)

#print axioms cardinalityWeighted_eleven_seven_shape_12
end UnionClosedBoundary.FiniteMask
