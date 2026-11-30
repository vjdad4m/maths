import CardinalityElevenTwoTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode127_30 : ShapeUnsat 11 elevenTwoShape127 elevenTwoFix127_30 := .leaf elevenTwoCombo127_30 (lpPass_from_binaryGeneric elevenTwoShape127 (shapeKnown 11 elevenTwoShape127) elevenTwoFix127_30 elevenTwoCombo127_30 elevenTwoMask127
    elevenTwoMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode127_30

end UnionClosedBoundary.FiniteMask
