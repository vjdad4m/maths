import CardinalityElevenTwoTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode127_50 : ShapeUnsat 11 elevenTwoShape127 elevenTwoFix127_50 := .leaf elevenTwoCombo127_50 (lpPass_from_binaryGeneric elevenTwoShape127 (shapeKnown 11 elevenTwoShape127) elevenTwoFix127_50 elevenTwoCombo127_50 elevenTwoMask127
    elevenTwoMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode127_50

end UnionClosedBoundary.FiniteMask
