import CardinalityTwelveSevenTiedFiveData
import CardinalityTwelveSevenTiedFiveOrbit0
import CardinalityTwelveSevenTiedFiveLeaf1
import CardinalityTwelveSevenTiedFiveLeaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFiveNode0 : ShapeUnsat 12 cardinalityTwelveSevenTiedFiveShape cardinalityTwelveSevenTiedFiveFix0 :=
  .orbit 7 cardinalityTwelveSevenTiedFiveWires0 cardinalityTwelveSevenTiedFiveOrbitOK0 cardinalityTwelveSevenTiedFiveNode1 cardinalityTwelveSevenTiedFiveNode2

theorem cardinalityTwelveSevenTiedFiveSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSevenTiedFiveShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSevenTiedFiveNode0)

#print axioms cardinalityTwelveSevenTiedFiveSound

#print axioms cardinalityTwelveSevenTiedFiveNode0

end UnionClosedBoundary.FiniteMask
