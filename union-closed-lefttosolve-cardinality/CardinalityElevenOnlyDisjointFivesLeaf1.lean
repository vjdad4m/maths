import CardinalityElevenOnlyDisjointFivesData

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 3500000

def cardinalityElevenOnlyDisjointFivesRows1 : DenseLPCombo 11 := [
  (1, .overlapBonus ), (1, .core (.base (.score 0))), (1, .core (.base (.score 1))), (1, .core (.base (.score 2))), (1, .core (.base (.score 3))),
  (1, .core (.base (.score 4))), (12, .core (.base (.fixed 224 false))), (12, .core (.base (.fixed 352 false))), (12, .core (.base (.fixed 416 false))), (12, .core (.base (.fixed 448 false))),
  (16, .core (.base (.fixed 480 false))), (12, .core (.base (.fixed 608 false))), (12, .core (.base (.fixed 672 false))), (12, .core (.base (.fixed 704 false))), (16, .core (.base (.fixed 736 false))),
  (12, .core (.base (.fixed 800 false))), (12, .core (.base (.fixed 832 false))), (16, .core (.base (.fixed 864 false))), (12, .core (.base (.fixed 896 false))), (16, .core (.base (.fixed 928 false))),
  (16, .core (.base (.fixed 960 false))), (12, .core (.base (.fixed 1120 false))), (12, .core (.base (.fixed 1184 false))), (12, .core (.base (.fixed 1216 false))), (16, .core (.base (.fixed 1248 false))),
  (12, .core (.base (.fixed 1312 false))), (12, .core (.base (.fixed 1344 false))), (16, .core (.base (.fixed 1376 false))), (12, .core (.base (.fixed 1408 false))), (16, .core (.base (.fixed 1440 false))),
  (16, .core (.base (.fixed 1472 false))), (12, .core (.base (.fixed 1568 false))), (12, .core (.base (.fixed 1600 false))), (16, .core (.base (.fixed 1632 false))), (12, .core (.base (.fixed 1664 false))),
  (16, .core (.base (.fixed 1696 false))), (16, .core (.base (.fixed 1728 false))), (12, .core (.base (.fixed 1792 false))), (16, .core (.base (.fixed 1824 false))), (16, .core (.base (.fixed 1856 false))),
  (16, .core (.base (.fixed 1920 false))), (30, .core (.base (.fixed 992 false))), (30, .core (.base (.fixed 1504 false))), (30, .core (.base (.fixed 1760 false))), (30, .core (.base (.fixed 1888 false))),
  (30, .core (.base (.fixed 1952 false))), (30, .core (.base (.fixed 1984 false)))]

def cardinalityElevenOnlyDisjointFivesNode1 : DenseShapeUnsat 11 cardinalityElevenOnlyDisjointFivesShape cardinalityElevenOnlyDisjointFivesFix1 :=
  .leaf cardinalityElevenOnlyDisjointFivesRows1 (densePass_from_elevenDense cardinalityElevenOnlyDisjointFivesShape (shapeKnown 11 cardinalityElevenOnlyDisjointFivesShape) cardinalityElevenOnlyDisjointFivesFix1
    cardinalityElevenOnlyDisjointFivesRows1 cardinalityElevenOnlyDisjointFivesSlots cardinalityElevenOnlyDisjointFivesSlots_ok (by decide +kernel) (by decide +kernel) (by decide +kernel))

#print axioms cardinalityElevenOnlyDisjointFivesNode1
end UnionClosedBoundary.FiniteMask
