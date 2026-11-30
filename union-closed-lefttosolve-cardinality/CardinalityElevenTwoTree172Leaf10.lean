import CardinalityElevenTwoTree172Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode172_10 : ShapeUnsat 11 elevenTwoShape172 elevenTwoFix172_10 := .leaf elevenTwoCombo172_10 (lpPass_from_binaryGeneric elevenTwoShape172 (shapeKnown 11 elevenTwoShape172) elevenTwoFix172_10 elevenTwoCombo172_10 elevenTwoMask172
    elevenTwoMask172_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode172_10

end UnionClosedBoundary.FiniteMask
