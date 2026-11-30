import CardinalityElevenTwoTree125Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode125_5 : ShapeUnsat 11 elevenTwoShape125 elevenTwoFix125_5 := .leaf elevenTwoCombo125_5 (lpPass_from_binaryGeneric elevenTwoShape125 (shapeKnown 11 elevenTwoShape125) elevenTwoFix125_5 elevenTwoCombo125_5 elevenTwoMask125
    elevenTwoMask125_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode125_5

end UnionClosedBoundary.FiniteMask
