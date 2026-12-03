import CardinalityTwelveSevenTiedTripleTwoPeripheralData
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit0
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit1
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit2
import CardinalityTwelveSevenTiedTripleTwoPeripheralOrbit3
import CardinalityTwelveSevenTiedTripleTwoPeripheralLeaf4
import CardinalityTwelveSevenTiedTripleTwoPeripheralLeaf5
import CardinalityTwelveSevenTiedTripleTwoPeripheralLeaf6
import CardinalityTwelveSevenTiedTripleTwoPeripheralLeaf7
import CardinalityTwelveSevenTiedTripleTwoPeripheralLeaf8

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private def cardinalityTwelveSevenTiedTripleTwoPeripheralNode3 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix3 :=
  .orbit 1031 cardinalityTwelveSevenTiedTripleTwoPeripheralWires3 cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK3 cardinalityTwelveSevenTiedTripleTwoPeripheralNode4 cardinalityTwelveSevenTiedTripleTwoPeripheralNode5

private def cardinalityTwelveSevenTiedTripleTwoPeripheralNode2 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix2 :=
  .orbit 3073 cardinalityTwelveSevenTiedTripleTwoPeripheralWires2 cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK2 cardinalityTwelveSevenTiedTripleTwoPeripheralNode3 cardinalityTwelveSevenTiedTripleTwoPeripheralNode6

private def cardinalityTwelveSevenTiedTripleTwoPeripheralNode1 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix1 :=
  .orbit 7 cardinalityTwelveSevenTiedTripleTwoPeripheralWires1 cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK1 cardinalityTwelveSevenTiedTripleTwoPeripheralNode2 cardinalityTwelveSevenTiedTripleTwoPeripheralNode7

def cardinalityTwelveSevenTiedTripleTwoPeripheralNode0 : ShapeUnsat 12 cardinalityTwelveSevenTiedTripleTwoPeripheralShape cardinalityTwelveSevenTiedTripleTwoPeripheralFix0 :=
  .orbit 1027 cardinalityTwelveSevenTiedTripleTwoPeripheralWires0 cardinalityTwelveSevenTiedTripleTwoPeripheralOrbitOK0 cardinalityTwelveSevenTiedTripleTwoPeripheralNode1 cardinalityTwelveSevenTiedTripleTwoPeripheralNode8

theorem cardinalityTwelveSevenTiedTripleTwoPeripheralSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSevenTiedTripleTwoPeripheralShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSevenTiedTripleTwoPeripheralNode0)

#print axioms cardinalityTwelveSevenTiedTripleTwoPeripheralSound

#print axioms cardinalityTwelveSevenTiedTripleTwoPeripheralNode0

end UnionClosedBoundary.FiniteMask
