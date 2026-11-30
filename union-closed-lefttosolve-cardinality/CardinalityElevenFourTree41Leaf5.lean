import CardinalityElevenFourTree41Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode41_5 : ShapeUnsat 11 elevenFourShape41 elevenFourFix41_5 := .leaf elevenFourCombo41_5 (lpPass_from_binaryGeneric elevenFourShape41 (shapeKnown 11 elevenFourShape41) elevenFourFix41_5 elevenFourCombo41_5 elevenFourMask41
    elevenFourMask41_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode41_5

end UnionClosedBoundary.FiniteMask
