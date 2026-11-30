import CardinalityElevenTwoTree58Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode58_5 : ShapeUnsat 11 elevenTwoShape58 elevenTwoFix58_5 := .leaf elevenTwoCombo58_5 (lpPass_from_binaryGeneric elevenTwoShape58 (shapeKnown 11 elevenTwoShape58) elevenTwoFix58_5 elevenTwoCombo58_5 elevenTwoMask58
    elevenTwoMask58_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode58_5

end UnionClosedBoundary.FiniteMask
