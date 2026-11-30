import CardinalityTwelveEightTiedFourData
import CardinalityTwelveEightTiedFourOrbit0
import CardinalityTwelveEightTiedFourOrbit1
import CardinalityTwelveEightTiedFourLeaf2
import CardinalityTwelveEightTiedFourLeaf3
import CardinalityTwelveEightTiedFourOrbit4
import CardinalityTwelveEightTiedFourLeaf5
import CardinalityTwelveEightTiedFourLeaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private def cardinalityTwelveEightTiedFourNode4 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix4 :=
  .orbit 25 cardinalityTwelveEightTiedFourWires4 cardinalityTwelveEightTiedFourOrbitOK4 cardinalityTwelveEightTiedFourNode5 cardinalityTwelveEightTiedFourNode6

private def cardinalityTwelveEightTiedFourNode1 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix1 :=
  .orbit 15 cardinalityTwelveEightTiedFourWires1 cardinalityTwelveEightTiedFourOrbitOK1 cardinalityTwelveEightTiedFourNode2 cardinalityTwelveEightTiedFourNode3

def cardinalityTwelveEightTiedFourNode0 : ShapeUnsat 12 cardinalityTwelveEightTiedFourShape cardinalityTwelveEightTiedFourFix0 :=
  .orbit 7 cardinalityTwelveEightTiedFourWires0 cardinalityTwelveEightTiedFourOrbitOK0 cardinalityTwelveEightTiedFourNode1 cardinalityTwelveEightTiedFourNode4

theorem cardinalityTwelveEightTiedFourSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveEightTiedFourShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveEightTiedFourNode0)

#print axioms cardinalityTwelveEightTiedFourSound

#print axioms cardinalityTwelveEightTiedFourNode0

end UnionClosedBoundary.FiniteMask
