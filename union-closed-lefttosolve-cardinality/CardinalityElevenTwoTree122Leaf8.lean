import CardinalityElevenTwoTree122Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode122_8 : ShapeUnsat 11 elevenTwoShape122 elevenTwoFix122_8 := .leaf elevenTwoCombo122_8 (lpPass_from_binaryGeneric elevenTwoShape122 (shapeKnown 11 elevenTwoShape122) elevenTwoFix122_8 elevenTwoCombo122_8 elevenTwoMask122
    elevenTwoMask122_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode122_8

end UnionClosedBoundary.FiniteMask
