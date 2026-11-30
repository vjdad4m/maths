import CardinalityElevenFourTree56Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode56_15 : ShapeUnsat 11 elevenFourShape56 elevenFourFix56_15 := .leaf elevenFourCombo56_15 (lpPass_from_binaryGeneric elevenFourShape56 (shapeKnown 11 elevenFourShape56) elevenFourFix56_15 elevenFourCombo56_15 elevenFourMask56
    elevenFourMask56_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode56_15

end UnionClosedBoundary.FiniteMask
