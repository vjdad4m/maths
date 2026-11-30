import CardinalityElevenTwoTree186Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode186_12 : ShapeUnsat 11 elevenTwoShape186 elevenTwoFix186_12 := .leaf elevenTwoCombo186_12 (lpPass_from_binaryGeneric elevenTwoShape186 (shapeKnown 11 elevenTwoShape186) elevenTwoFix186_12 elevenTwoCombo186_12 elevenTwoMask186
    elevenTwoMask186_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode186_12

end UnionClosedBoundary.FiniteMask
