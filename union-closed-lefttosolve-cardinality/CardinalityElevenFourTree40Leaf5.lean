import CardinalityElevenFourTree40Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode40_5 : ShapeUnsat 11 elevenFourShape40 elevenFourFix40_5 := .leaf elevenFourCombo40_5 (lpPass_from_binaryGeneric elevenFourShape40 (shapeKnown 11 elevenFourShape40) elevenFourFix40_5 elevenFourCombo40_5 elevenFourMask40
    elevenFourMask40_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode40_5

end UnionClosedBoundary.FiniteMask
