import CardinalityElevenThreeTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode6_4 : ShapeUnsat 11 elevenThreeShape6 elevenThreeFix6_4 := .leaf elevenThreeCombo6_4 (lpPass_from_binaryGeneric elevenThreeShape6 (shapeKnown 11 elevenThreeShape6) elevenThreeFix6_4 elevenThreeCombo6_4 elevenThreeMask6
    elevenThreeMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode6_4

end UnionClosedBoundary.FiniteMask
