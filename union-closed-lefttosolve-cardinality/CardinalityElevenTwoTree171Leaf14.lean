import CardinalityElevenTwoTree171Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode171_14 : ShapeUnsat 11 elevenTwoShape171 elevenTwoFix171_14 := .leaf elevenTwoCombo171_14 (lpPass_from_binaryGeneric elevenTwoShape171 (shapeKnown 11 elevenTwoShape171) elevenTwoFix171_14 elevenTwoCombo171_14 elevenTwoMask171
    elevenTwoMask171_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode171_14

end UnionClosedBoundary.FiniteMask
