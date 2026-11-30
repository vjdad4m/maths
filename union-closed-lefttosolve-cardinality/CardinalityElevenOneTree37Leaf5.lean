import CardinalityElevenOneTree37Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode37_5 : ShapeUnsat 11 elevenOneShape37 elevenOneFix37_5 := .leaf elevenOneCombo37_5 (lpPass_from_binaryGeneric elevenOneShape37 (shapeKnown 11 elevenOneShape37) elevenOneFix37_5 elevenOneCombo37_5 elevenOneMask37
    elevenOneMask37_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode37_5

end UnionClosedBoundary.FiniteMask
