import CardinalityElevenFourTree32Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode32_6 : ShapeUnsat 11 elevenFourShape32 elevenFourFix32_6 := .leaf elevenFourCombo32_6 (lpPass_from_binaryGeneric elevenFourShape32 (shapeKnown 11 elevenFourShape32) elevenFourFix32_6 elevenFourCombo32_6 elevenFourMask32
    elevenFourMask32_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode32_6

end UnionClosedBoundary.FiniteMask
