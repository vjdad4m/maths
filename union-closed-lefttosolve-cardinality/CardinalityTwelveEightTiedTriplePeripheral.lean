import CardinalityTwelveEightTiedTriplePeripheralData
import CardinalityTwelveEightTiedTriplePeripheralOrbit0
import CardinalityTwelveEightTiedTriplePeripheralOrbit1
import CardinalityTwelveEightTiedTriplePeripheralOrbit2
import CardinalityTwelveEightTiedTriplePeripheralLeaf3
import CardinalityTwelveEightTiedTriplePeripheralLeaf4
import CardinalityTwelveEightTiedTriplePeripheralLeaf5
import CardinalityTwelveEightTiedTriplePeripheralOrbit6
import CardinalityTwelveEightTiedTriplePeripheralLeaf7
import CardinalityTwelveEightTiedTriplePeripheralLeaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private def cardinalityTwelveEightTiedTriplePeripheralNode6 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix6 :=
  .orbit 25 cardinalityTwelveEightTiedTriplePeripheralWires6 cardinalityTwelveEightTiedTriplePeripheralOrbitOK6 cardinalityTwelveEightTiedTriplePeripheralNode7 cardinalityTwelveEightTiedTriplePeripheralNode8

private def cardinalityTwelveEightTiedTriplePeripheralNode2 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix2 :=
  .orbit 15 cardinalityTwelveEightTiedTriplePeripheralWires2 cardinalityTwelveEightTiedTriplePeripheralOrbitOK2 cardinalityTwelveEightTiedTriplePeripheralNode3 cardinalityTwelveEightTiedTriplePeripheralNode4

private def cardinalityTwelveEightTiedTriplePeripheralNode1 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix1 :=
  .orbit 2051 cardinalityTwelveEightTiedTriplePeripheralWires1 cardinalityTwelveEightTiedTriplePeripheralOrbitOK1 cardinalityTwelveEightTiedTriplePeripheralNode2 cardinalityTwelveEightTiedTriplePeripheralNode5

def cardinalityTwelveEightTiedTriplePeripheralNode0 : ShapeUnsat 12 cardinalityTwelveEightTiedTriplePeripheralShape cardinalityTwelveEightTiedTriplePeripheralFix0 :=
  .orbit 7 cardinalityTwelveEightTiedTriplePeripheralWires0 cardinalityTwelveEightTiedTriplePeripheralOrbitOK0 cardinalityTwelveEightTiedTriplePeripheralNode1 cardinalityTwelveEightTiedTriplePeripheralNode6

theorem cardinalityTwelveEightTiedTriplePeripheralSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveEightTiedTriplePeripheralShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveEightTiedTriplePeripheralNode0)

#print axioms cardinalityTwelveEightTiedTriplePeripheralSound

#print axioms cardinalityTwelveEightTiedTriplePeripheralNode0

end UnionClosedBoundary.FiniteMask
