import CardinalityElevenFourTree40Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode40_7 : ShapeUnsat 11 elevenFourShape40 elevenFourFix40_7 := .leaf elevenFourCombo40_7 (lpPass_from_binaryGeneric elevenFourShape40 (shapeKnown 11 elevenFourShape40) elevenFourFix40_7 elevenFourCombo40_7 elevenFourMask40
    elevenFourMask40_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode40_7

end UnionClosedBoundary.FiniteMask
