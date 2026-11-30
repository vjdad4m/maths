import CardinalityElevenThreeTree101Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode101_11 : ShapeUnsat 11 elevenThreeShape101 elevenThreeFix101_11 := .leaf elevenThreeCombo101_11 (lpPass_from_binaryGeneric elevenThreeShape101 (shapeKnown 11 elevenThreeShape101) elevenThreeFix101_11 elevenThreeCombo101_11 elevenThreeMask101
    elevenThreeMask101_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode101_11

end UnionClosedBoundary.FiniteMask
