import CardinalityElevenFourTree73Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode73_7 : ShapeUnsat 11 elevenFourShape73 elevenFourFix73_7 := .leaf elevenFourCombo73_7 (lpPass_from_binaryGeneric elevenFourShape73 (shapeKnown 11 elevenFourShape73) elevenFourFix73_7 elevenFourCombo73_7 elevenFourMask73
    elevenFourMask73_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode73_7

end UnionClosedBoundary.FiniteMask
