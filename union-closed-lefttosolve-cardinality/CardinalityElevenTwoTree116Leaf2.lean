import CardinalityElevenTwoTree116Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode116_2 : ShapeUnsat 11 elevenTwoShape116 elevenTwoFix116_2 := .leaf elevenTwoCombo116_2 (lpPass_from_binaryGeneric elevenTwoShape116 (shapeKnown 11 elevenTwoShape116) elevenTwoFix116_2 elevenTwoCombo116_2 elevenTwoMask116
    elevenTwoMask116_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode116_2

end UnionClosedBoundary.FiniteMask
