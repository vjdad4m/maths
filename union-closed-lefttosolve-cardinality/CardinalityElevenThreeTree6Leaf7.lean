import CardinalityElevenThreeTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode6_7 : ShapeUnsat 11 elevenThreeShape6 elevenThreeFix6_7 := .leaf elevenThreeCombo6_7 (lpPass_from_binaryGeneric elevenThreeShape6 (shapeKnown 11 elevenThreeShape6) elevenThreeFix6_7 elevenThreeCombo6_7 elevenThreeMask6
    elevenThreeMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode6_7

end UnionClosedBoundary.FiniteMask
