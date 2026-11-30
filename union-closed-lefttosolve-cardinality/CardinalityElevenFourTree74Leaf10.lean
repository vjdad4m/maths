import CardinalityElevenFourTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode74_10 : ShapeUnsat 11 elevenFourShape74 elevenFourFix74_10 := .leaf elevenFourCombo74_10 (lpPass_from_binaryGeneric elevenFourShape74 (shapeKnown 11 elevenFourShape74) elevenFourFix74_10 elevenFourCombo74_10 elevenFourMask74
    elevenFourMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode74_10

end UnionClosedBoundary.FiniteMask
