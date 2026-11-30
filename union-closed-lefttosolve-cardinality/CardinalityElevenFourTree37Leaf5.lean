import CardinalityElevenFourTree37Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode37_5 : ShapeUnsat 11 elevenFourShape37 elevenFourFix37_5 := .leaf elevenFourCombo37_5 (lpPass_from_binaryGeneric elevenFourShape37 (shapeKnown 11 elevenFourShape37) elevenFourFix37_5 elevenFourCombo37_5 elevenFourMask37
    elevenFourMask37_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode37_5

end UnionClosedBoundary.FiniteMask
