import CardinalityElevenTwoTree170Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode170_3 : ShapeUnsat 11 elevenTwoShape170 elevenTwoFix170_3 := .leaf elevenTwoCombo170_3 (lpPass_from_binaryGeneric elevenTwoShape170 (shapeKnown 11 elevenTwoShape170) elevenTwoFix170_3 elevenTwoCombo170_3 elevenTwoMask170
    elevenTwoMask170_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode170_3

end UnionClosedBoundary.FiniteMask
