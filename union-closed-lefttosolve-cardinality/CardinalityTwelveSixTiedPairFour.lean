import CardinalityTwelveSixTiedPairFourData
import CardinalityTwelveSixTiedPairFourOrbit0
import CardinalityTwelveSixTiedPairFourLeaf1
import CardinalityTwelveSixTiedPairFourLeaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTiedPairFourNode0 : ShapeUnsat 12 cardinalityTwelveSixTiedPairFourShape cardinalityTwelveSixTiedPairFourFix0 :=
  .orbit 7 cardinalityTwelveSixTiedPairFourWires0 cardinalityTwelveSixTiedPairFourOrbitOK0 cardinalityTwelveSixTiedPairFourNode1 cardinalityTwelveSixTiedPairFourNode2

theorem cardinalityTwelveSixTiedPairFourSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSixTiedPairFourShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSixTiedPairFourNode0)

#print axioms cardinalityTwelveSixTiedPairFourSound

#print axioms cardinalityTwelveSixTiedPairFourNode0

end UnionClosedBoundary.FiniteMask
