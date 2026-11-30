import CardinalityElevenTwoTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode127_11 : ShapeUnsat 11 elevenTwoShape127 elevenTwoFix127_11 := .leaf elevenTwoCombo127_11 (lpPass_from_binaryGeneric elevenTwoShape127 (shapeKnown 11 elevenTwoShape127) elevenTwoFix127_11 elevenTwoCombo127_11 elevenTwoMask127
    elevenTwoMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode127_11

end UnionClosedBoundary.FiniteMask
