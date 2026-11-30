import CardinalityElevenFourTree13Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode13_2 : ShapeUnsat 11 elevenFourShape13 elevenFourFix13_2 := .leaf elevenFourCombo13_2 (lpPass_from_binaryGeneric elevenFourShape13 (shapeKnown 11 elevenFourShape13) elevenFourFix13_2 elevenFourCombo13_2 elevenFourMask13
    elevenFourMask13_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode13_2

end UnionClosedBoundary.FiniteMask
