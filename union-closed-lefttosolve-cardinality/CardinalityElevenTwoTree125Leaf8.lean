import CardinalityElevenTwoTree125Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode125_8 : ShapeUnsat 11 elevenTwoShape125 elevenTwoFix125_8 := .leaf elevenTwoCombo125_8 (lpPass_from_binaryGeneric elevenTwoShape125 (shapeKnown 11 elevenTwoShape125) elevenTwoFix125_8 elevenTwoCombo125_8 elevenTwoMask125
    elevenTwoMask125_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode125_8

end UnionClosedBoundary.FiniteMask
