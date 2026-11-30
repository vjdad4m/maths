import CardinalityElevenTwoTree172Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode172_4 : ShapeUnsat 11 elevenTwoShape172 elevenTwoFix172_4 := .leaf elevenTwoCombo172_4 (lpPass_from_binaryGeneric elevenTwoShape172 (shapeKnown 11 elevenTwoShape172) elevenTwoFix172_4 elevenTwoCombo172_4 elevenTwoMask172
    elevenTwoMask172_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode172_4

end UnionClosedBoundary.FiniteMask
