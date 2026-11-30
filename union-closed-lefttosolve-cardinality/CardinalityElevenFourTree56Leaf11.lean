import CardinalityElevenFourTree56Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode56_11 : ShapeUnsat 11 elevenFourShape56 elevenFourFix56_11 := .leaf elevenFourCombo56_11 (lpPass_from_binaryGeneric elevenFourShape56 (shapeKnown 11 elevenFourShape56) elevenFourFix56_11 elevenFourCombo56_11 elevenFourMask56
    elevenFourMask56_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode56_11

end UnionClosedBoundary.FiniteMask
