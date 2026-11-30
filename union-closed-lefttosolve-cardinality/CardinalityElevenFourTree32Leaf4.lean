import CardinalityElevenFourTree32Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode32_4 : ShapeUnsat 11 elevenFourShape32 elevenFourFix32_4 := .leaf elevenFourCombo32_4 (lpPass_from_binaryGeneric elevenFourShape32 (shapeKnown 11 elevenFourShape32) elevenFourFix32_4 elevenFourCombo32_4 elevenFourMask32
    elevenFourMask32_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode32_4

end UnionClosedBoundary.FiniteMask
