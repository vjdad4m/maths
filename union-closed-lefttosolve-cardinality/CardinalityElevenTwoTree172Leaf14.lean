import CardinalityElevenTwoTree172Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode172_14 : ShapeUnsat 11 elevenTwoShape172 elevenTwoFix172_14 := .leaf elevenTwoCombo172_14 (lpPass_from_binaryGeneric elevenTwoShape172 (shapeKnown 11 elevenTwoShape172) elevenTwoFix172_14 elevenTwoCombo172_14 elevenTwoMask172
    elevenTwoMask172_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode172_14

end UnionClosedBoundary.FiniteMask
