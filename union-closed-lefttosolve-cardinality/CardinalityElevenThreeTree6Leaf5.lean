import CardinalityElevenThreeTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode6_5 : ShapeUnsat 11 elevenThreeShape6 elevenThreeFix6_5 := .leaf elevenThreeCombo6_5 (lpPass_from_binaryGeneric elevenThreeShape6 (shapeKnown 11 elevenThreeShape6) elevenThreeFix6_5 elevenThreeCombo6_5 elevenThreeMask6
    elevenThreeMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode6_5

end UnionClosedBoundary.FiniteMask
