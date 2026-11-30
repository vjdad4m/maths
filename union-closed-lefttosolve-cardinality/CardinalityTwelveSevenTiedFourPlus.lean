import CardinalityTwelveSevenTiedFourPlusData
import CardinalityTwelveSevenTiedFourPlusOrbit0
import CardinalityTwelveSevenTiedFourPlusLeaf1
import CardinalityTwelveSevenTiedFourPlusLeaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourPlusNode0 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourPlusShape cardinalityTwelveSevenTiedFourPlusFix0 :=
  .orbit 7 cardinalityTwelveSevenTiedFourPlusWires0 cardinalityTwelveSevenTiedFourPlusOrbitOK0 cardinalityTwelveSevenTiedFourPlusNode1 cardinalityTwelveSevenTiedFourPlusNode2

theorem cardinalityTwelveSevenTiedFourPlusSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSevenTiedFourPlusShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSevenTiedFourPlusNode0)

#print axioms cardinalityTwelveSevenTiedFourPlusSound

#print axioms cardinalityTwelveSevenTiedFourPlusNode0

end UnionClosedBoundary.FiniteMask
