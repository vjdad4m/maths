import CardinalityElevenTwoTree122Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode122_11 : ShapeUnsat 11 elevenTwoShape122 elevenTwoFix122_11 := .leaf elevenTwoCombo122_11 (lpPass_from_binaryGeneric elevenTwoShape122 (shapeKnown 11 elevenTwoShape122) elevenTwoFix122_11 elevenTwoCombo122_11 elevenTwoMask122
    elevenTwoMask122_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode122_11

end UnionClosedBoundary.FiniteMask
