import CardinalityElevenTwoTree170Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode170_2 : ShapeUnsat 11 elevenTwoShape170 elevenTwoFix170_2 := .leaf elevenTwoCombo170_2 (lpPass_from_binaryGeneric elevenTwoShape170 (shapeKnown 11 elevenTwoShape170) elevenTwoFix170_2 elevenTwoCombo170_2 elevenTwoMask170
    elevenTwoMask170_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode170_2

end UnionClosedBoundary.FiniteMask
