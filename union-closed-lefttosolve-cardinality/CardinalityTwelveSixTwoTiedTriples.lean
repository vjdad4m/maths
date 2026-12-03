import CardinalityTwelveSixTwoTiedTriplesData
import CardinalityTwelveSixTwoTiedTriplesOrbit0
import CardinalityTwelveSixTwoTiedTriplesLeaf1
import CardinalityTwelveSixTwoTiedTriplesLeaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityTwelveSixTwoTiedTriplesNode0 : ShapeUnsat 12 cardinalityTwelveSixTwoTiedTriplesShape cardinalityTwelveSixTwoTiedTriplesFix0 :=
  .orbit 7 cardinalityTwelveSixTwoTiedTriplesWires0 cardinalityTwelveSixTwoTiedTriplesOrbitOK0 cardinalityTwelveSixTwoTiedTriplesNode1 cardinalityTwelveSixTwoTiedTriplesNode2

theorem cardinalityTwelveSixTwoTiedTriplesSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSixTwoTiedTriplesShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSixTwoTiedTriplesNode0)

#print axioms cardinalityTwelveSixTwoTiedTriplesSound

#print axioms cardinalityTwelveSixTwoTiedTriplesNode0

end UnionClosedBoundary.FiniteMask
