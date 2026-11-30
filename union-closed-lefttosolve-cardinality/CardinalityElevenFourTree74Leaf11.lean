import CardinalityElevenFourTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode74_11 : ShapeUnsat 11 elevenFourShape74 elevenFourFix74_11 := .leaf elevenFourCombo74_11 (lpPass_from_binaryGeneric elevenFourShape74 (shapeKnown 11 elevenFourShape74) elevenFourFix74_11 elevenFourCombo74_11 elevenFourMask74
    elevenFourMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode74_11

end UnionClosedBoundary.FiniteMask
