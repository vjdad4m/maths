import CardinalityElevenFourTree0Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode0_2 : ShapeUnsat 11 elevenFourShape0 elevenFourFix0_2 := .leaf elevenFourCombo0_2 (lpPass_from_binaryGeneric elevenFourShape0 (shapeKnown 11 elevenFourShape0) elevenFourFix0_2 elevenFourCombo0_2 elevenFourMask0
    elevenFourMask0_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode0_2

end UnionClosedBoundary.FiniteMask
