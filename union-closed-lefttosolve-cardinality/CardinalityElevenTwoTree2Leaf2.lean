import CardinalityElevenTwoTree2Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode2_2 : ShapeUnsat 11 elevenTwoShape2 elevenTwoFix2_2 := .leaf elevenTwoCombo2_2 (lpPass_from_binaryGeneric elevenTwoShape2 (shapeKnown 11 elevenTwoShape2) elevenTwoFix2_2 elevenTwoCombo2_2 elevenTwoMask2
    elevenTwoMask2_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode2_2

end UnionClosedBoundary.FiniteMask
