import CardinalityElevenFourTree37Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode37_6 : ShapeUnsat 11 elevenFourShape37 elevenFourFix37_6 := .leaf elevenFourCombo37_6 (lpPass_from_binaryGeneric elevenFourShape37 (shapeKnown 11 elevenFourShape37) elevenFourFix37_6 elevenFourCombo37_6 elevenFourMask37
    elevenFourMask37_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode37_6

end UnionClosedBoundary.FiniteMask
