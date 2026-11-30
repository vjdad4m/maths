import CardinalityElevenTwoTree122Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode122_10 : ShapeUnsat 11 elevenTwoShape122 elevenTwoFix122_10 := .leaf elevenTwoCombo122_10 (lpPass_from_binaryGeneric elevenTwoShape122 (shapeKnown 11 elevenTwoShape122) elevenTwoFix122_10 elevenTwoCombo122_10 elevenTwoMask122
    elevenTwoMask122_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode122_10

end UnionClosedBoundary.FiniteMask
