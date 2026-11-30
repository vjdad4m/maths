import CardinalityElevenFourTree2Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode2_5 : ShapeUnsat 11 elevenFourShape2 elevenFourFix2_5 := .leaf elevenFourCombo2_5 (lpPass_from_binaryGeneric elevenFourShape2 (shapeKnown 11 elevenFourShape2) elevenFourFix2_5 elevenFourCombo2_5 elevenFourMask2
    elevenFourMask2_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode2_5

end UnionClosedBoundary.FiniteMask
