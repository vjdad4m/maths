import CardinalityElevenFourTree41Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode41_4 : ShapeUnsat 11 elevenFourShape41 elevenFourFix41_4 := .leaf elevenFourCombo41_4 (lpPass_from_binaryGeneric elevenFourShape41 (shapeKnown 11 elevenFourShape41) elevenFourFix41_4 elevenFourCombo41_4 elevenFourMask41
    elevenFourMask41_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode41_4

end UnionClosedBoundary.FiniteMask
