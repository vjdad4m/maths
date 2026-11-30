import CardinalityElevenTwoTree172Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode172_18 : ShapeUnsat 11 elevenTwoShape172 elevenTwoFix172_18 := .leaf elevenTwoCombo172_18 (lpPass_from_binaryGeneric elevenTwoShape172 (shapeKnown 11 elevenTwoShape172) elevenTwoFix172_18 elevenTwoCombo172_18 elevenTwoMask172
    elevenTwoMask172_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode172_18

end UnionClosedBoundary.FiniteMask
