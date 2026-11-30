import CardinalityElevenThreeTree101Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode101_13 : ShapeUnsat 11 elevenThreeShape101 elevenThreeFix101_13 := .leaf elevenThreeCombo101_13 (lpPass_from_binaryGeneric elevenThreeShape101 (shapeKnown 11 elevenThreeShape101) elevenThreeFix101_13 elevenThreeCombo101_13 elevenThreeMask101
    elevenThreeMask101_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode101_13

end UnionClosedBoundary.FiniteMask
