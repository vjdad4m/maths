import CardinalityElevenThreeTree101Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode101_12 : ShapeUnsat 11 elevenThreeShape101 elevenThreeFix101_12 := .leaf elevenThreeCombo101_12 (lpPass_from_binaryGeneric elevenThreeShape101 (shapeKnown 11 elevenThreeShape101) elevenThreeFix101_12 elevenThreeCombo101_12 elevenThreeMask101
    elevenThreeMask101_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode101_12

end UnionClosedBoundary.FiniteMask
