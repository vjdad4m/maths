import CardinalityElevenTwoTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode127_20 : ShapeUnsat 11 elevenTwoShape127 elevenTwoFix127_20 := .leaf elevenTwoCombo127_20 (lpPass_from_binaryGeneric elevenTwoShape127 (shapeKnown 11 elevenTwoShape127) elevenTwoFix127_20 elevenTwoCombo127_20 elevenTwoMask127
    elevenTwoMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode127_20

end UnionClosedBoundary.FiniteMask
