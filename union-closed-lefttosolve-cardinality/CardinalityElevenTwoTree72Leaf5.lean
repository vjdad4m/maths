import CardinalityElevenTwoTree72Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode72_5 : ShapeUnsat 11 elevenTwoShape72 elevenTwoFix72_5 := .leaf elevenTwoCombo72_5 (lpPass_from_binaryGeneric elevenTwoShape72 (shapeKnown 11 elevenTwoShape72) elevenTwoFix72_5 elevenTwoCombo72_5 elevenTwoMask72
    elevenTwoMask72_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode72_5

end UnionClosedBoundary.FiniteMask
