import CardinalityElevenFourTree56Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode56_12 : ShapeUnsat 11 elevenFourShape56 elevenFourFix56_12 := .leaf elevenFourCombo56_12 (lpPass_from_binaryGeneric elevenFourShape56 (shapeKnown 11 elevenFourShape56) elevenFourFix56_12 elevenFourCombo56_12 elevenFourMask56
    elevenFourMask56_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode56_12

end UnionClosedBoundary.FiniteMask
