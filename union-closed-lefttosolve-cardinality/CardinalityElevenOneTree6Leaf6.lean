import CardinalityElevenOneTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode6_6 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_6 := .leaf elevenOneCombo6_6 (lpPass_from_binaryGeneric elevenOneShape6 (shapeKnown 11 elevenOneShape6) elevenOneFix6_6 elevenOneCombo6_6 elevenOneMask6
    elevenOneMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode6_6

end UnionClosedBoundary.FiniteMask
