import CardinalityElevenFourTree13Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode13_3 : ShapeUnsat 11 elevenFourShape13 elevenFourFix13_3 := .leaf elevenFourCombo13_3 (lpPass_from_binaryGeneric elevenFourShape13 (shapeKnown 11 elevenFourShape13) elevenFourFix13_3 elevenFourCombo13_3 elevenFourMask13
    elevenFourMask13_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode13_3

end UnionClosedBoundary.FiniteMask
