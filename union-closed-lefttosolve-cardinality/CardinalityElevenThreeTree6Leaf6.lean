import CardinalityElevenThreeTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode6_6 : ShapeUnsat 11 elevenThreeShape6 elevenThreeFix6_6 := .leaf elevenThreeCombo6_6 (lpPass_from_binaryGeneric elevenThreeShape6 (shapeKnown 11 elevenThreeShape6) elevenThreeFix6_6 elevenThreeCombo6_6 elevenThreeMask6
    elevenThreeMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode6_6

end UnionClosedBoundary.FiniteMask
