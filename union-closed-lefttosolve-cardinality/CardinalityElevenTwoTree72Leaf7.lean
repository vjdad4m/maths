import CardinalityElevenTwoTree72Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode72_7 : ShapeUnsat 11 elevenTwoShape72 elevenTwoFix72_7 := .leaf elevenTwoCombo72_7 (lpPass_from_binaryGeneric elevenTwoShape72 (shapeKnown 11 elevenTwoShape72) elevenTwoFix72_7 elevenTwoCombo72_7 elevenTwoMask72
    elevenTwoMask72_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode72_7

end UnionClosedBoundary.FiniteMask
