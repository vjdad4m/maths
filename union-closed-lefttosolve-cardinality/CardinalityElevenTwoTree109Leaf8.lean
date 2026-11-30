import CardinalityElevenTwoTree109Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode109_8 : ShapeUnsat 11 elevenTwoShape109 elevenTwoFix109_8 := .leaf elevenTwoCombo109_8 (lpPass_from_binaryGeneric elevenTwoShape109 (shapeKnown 11 elevenTwoShape109) elevenTwoFix109_8 elevenTwoCombo109_8 elevenTwoMask109
    elevenTwoMask109_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode109_8

end UnionClosedBoundary.FiniteMask
