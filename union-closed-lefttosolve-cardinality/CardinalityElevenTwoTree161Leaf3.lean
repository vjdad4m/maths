import CardinalityElevenTwoTree161Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode161_3 : ShapeUnsat 11 elevenTwoShape161 elevenTwoFix161_3 := .leaf elevenTwoCombo161_3 (lpPass_from_binaryGeneric elevenTwoShape161 (shapeKnown 11 elevenTwoShape161) elevenTwoFix161_3 elevenTwoCombo161_3 elevenTwoMask161
    elevenTwoMask161_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode161_3

end UnionClosedBoundary.FiniteMask
