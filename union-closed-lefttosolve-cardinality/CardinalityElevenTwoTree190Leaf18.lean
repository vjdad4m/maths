import CardinalityElevenTwoTree190Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode190_18 : ShapeUnsat 11 elevenTwoShape190 elevenTwoFix190_18 := .leaf elevenTwoCombo190_18 (lpPass_from_binaryGeneric elevenTwoShape190 (shapeKnown 11 elevenTwoShape190) elevenTwoFix190_18 elevenTwoCombo190_18 elevenTwoMask190
    elevenTwoMask190_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode190_18

end UnionClosedBoundary.FiniteMask
