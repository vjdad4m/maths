import CardinalityTwelveSevenTiedFourSeparateData
import CardinalityTwelveSevenTiedFourSeparateOrbit0
import CardinalityTwelveSevenTiedFourSeparateLeaf1
import CardinalityTwelveSevenTiedFourSeparateLeaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSevenTiedFourSeparateNode0 : ShapeUnsat 12 cardinalityTwelveSevenTiedFourSeparateShape cardinalityTwelveSevenTiedFourSeparateFix0 :=
  .orbit 7 cardinalityTwelveSevenTiedFourSeparateWires0 cardinalityTwelveSevenTiedFourSeparateOrbitOK0 cardinalityTwelveSevenTiedFourSeparateNode1 cardinalityTwelveSevenTiedFourSeparateNode2

theorem cardinalityTwelveSevenTiedFourSeparateSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSevenTiedFourSeparateShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSevenTiedFourSeparateNode0)

#print axioms cardinalityTwelveSevenTiedFourSeparateSound

#print axioms cardinalityTwelveSevenTiedFourSeparateNode0

end UnionClosedBoundary.FiniteMask
