import CardinalityTwelveSevenSingletonAndTriplePeripheralData
import CardinalityTwelveSevenSingletonAndTriplePeripheralOrbit0
import CardinalityTwelveSevenSingletonAndTriplePeripheralOrbit1
import CardinalityTwelveSevenSingletonAndTriplePeripheralOrbit2
import CardinalityTwelveSevenSingletonAndTriplePeripheralLeaf3
import CardinalityTwelveSevenSingletonAndTriplePeripheralLeaf4
import CardinalityTwelveSevenSingletonAndTriplePeripheralLeaf5
import CardinalityTwelveSevenSingletonAndTriplePeripheralLeaf6

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

private def cardinalityTwelveSevenSingletonAndTriplePeripheralNode2 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix2 :=
  .orbit 2051 cardinalityTwelveSevenSingletonAndTriplePeripheralWires2 cardinalityTwelveSevenSingletonAndTriplePeripheralOrbitOK2 cardinalityTwelveSevenSingletonAndTriplePeripheralNode3 cardinalityTwelveSevenSingletonAndTriplePeripheralNode4

private def cardinalityTwelveSevenSingletonAndTriplePeripheralNode1 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix1 :=
  .orbit 131 cardinalityTwelveSevenSingletonAndTriplePeripheralWires1 cardinalityTwelveSevenSingletonAndTriplePeripheralOrbitOK1 cardinalityTwelveSevenSingletonAndTriplePeripheralNode2 cardinalityTwelveSevenSingletonAndTriplePeripheralNode5

def cardinalityTwelveSevenSingletonAndTriplePeripheralNode0 : ShapeUnsat 12 cardinalityTwelveSevenSingletonAndTriplePeripheralShape cardinalityTwelveSevenSingletonAndTriplePeripheralFix0 :=
  .orbit 7 cardinalityTwelveSevenSingletonAndTriplePeripheralWires0 cardinalityTwelveSevenSingletonAndTriplePeripheralOrbitOK0 cardinalityTwelveSevenSingletonAndTriplePeripheralNode1 cardinalityTwelveSevenSingletonAndTriplePeripheralNode6

theorem cardinalityTwelveSevenSingletonAndTriplePeripheralSound
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 12 F U) (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=cardinalityTwelveSevenSingletonAndTriplePeripheralShape) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ cardinalityTwelveSevenSingletonAndTriplePeripheralNode0)

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralSound

#print axioms cardinalityTwelveSevenSingletonAndTriplePeripheralNode0

end UnionClosedBoundary.FiniteMask
