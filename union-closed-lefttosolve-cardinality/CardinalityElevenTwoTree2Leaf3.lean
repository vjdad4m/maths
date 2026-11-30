import CardinalityElevenTwoTree2Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode2_3 : ShapeUnsat 11 elevenTwoShape2 elevenTwoFix2_3 := .leaf elevenTwoCombo2_3 (lpPass_from_binaryGeneric elevenTwoShape2 (shapeKnown 11 elevenTwoShape2) elevenTwoFix2_3 elevenTwoCombo2_3 elevenTwoMask2
    elevenTwoMask2_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode2_3

end UnionClosedBoundary.FiniteMask
