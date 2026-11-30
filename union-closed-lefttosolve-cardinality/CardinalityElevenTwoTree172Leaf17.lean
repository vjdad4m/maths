import CardinalityElevenTwoTree172Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode172_17 : ShapeUnsat 11 elevenTwoShape172 elevenTwoFix172_17 := .leaf elevenTwoCombo172_17 (lpPass_from_binaryGeneric elevenTwoShape172 (shapeKnown 11 elevenTwoShape172) elevenTwoFix172_17 elevenTwoCombo172_17 elevenTwoMask172
    elevenTwoMask172_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode172_17

end UnionClosedBoundary.FiniteMask
