import CardinalityElevenFourTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode74_13 : ShapeUnsat 11 elevenFourShape74 elevenFourFix74_13 := .leaf elevenFourCombo74_13 (lpPass_from_binaryGeneric elevenFourShape74 (shapeKnown 11 elevenFourShape74) elevenFourFix74_13 elevenFourCombo74_13 elevenFourMask74
    elevenFourMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode74_13

end UnionClosedBoundary.FiniteMask
