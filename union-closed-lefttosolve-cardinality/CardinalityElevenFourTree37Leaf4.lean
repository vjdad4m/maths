import CardinalityElevenFourTree37Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode37_4 : ShapeUnsat 11 elevenFourShape37 elevenFourFix37_4 := .leaf elevenFourCombo37_4 (lpPass_from_binaryGeneric elevenFourShape37 (shapeKnown 11 elevenFourShape37) elevenFourFix37_4 elevenFourCombo37_4 elevenFourMask37
    elevenFourMask37_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode37_4

end UnionClosedBoundary.FiniteMask
