import CardinalityElevenOneTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode6_9 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_9 := .leaf elevenOneCombo6_9 (lpPass_from_binaryGeneric elevenOneShape6 (shapeKnown 11 elevenOneShape6) elevenOneFix6_9 elevenOneCombo6_9 elevenOneMask6
    elevenOneMask6_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode6_9

end UnionClosedBoundary.FiniteMask
