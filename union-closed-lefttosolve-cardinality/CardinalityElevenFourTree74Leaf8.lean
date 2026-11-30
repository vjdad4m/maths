import CardinalityElevenFourTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode74_8 : ShapeUnsat 11 elevenFourShape74 elevenFourFix74_8 := .leaf elevenFourCombo74_8 (lpPass_from_binaryGeneric elevenFourShape74 (shapeKnown 11 elevenFourShape74) elevenFourFix74_8 elevenFourCombo74_8 elevenFourMask74
    elevenFourMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode74_8

end UnionClosedBoundary.FiniteMask
