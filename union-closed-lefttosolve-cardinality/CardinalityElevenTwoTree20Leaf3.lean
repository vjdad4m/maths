import CardinalityElevenTwoTree20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode20_3 : ShapeUnsat 11 elevenTwoShape20 elevenTwoFix20_3 := .leaf elevenTwoCombo20_3 (lpPass_from_binaryGeneric elevenTwoShape20 (shapeKnown 11 elevenTwoShape20) elevenTwoFix20_3 elevenTwoCombo20_3 elevenTwoMask20
    elevenTwoMask20_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode20_3

end UnionClosedBoundary.FiniteMask
