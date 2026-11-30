import CardinalityElevenFourTree56Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode56_16 : ShapeUnsat 11 elevenFourShape56 elevenFourFix56_16 := .leaf elevenFourCombo56_16 (lpPass_from_binaryGeneric elevenFourShape56 (shapeKnown 11 elevenFourShape56) elevenFourFix56_16 elevenFourCombo56_16 elevenFourMask56
    elevenFourMask56_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode56_16

end UnionClosedBoundary.FiniteMask
