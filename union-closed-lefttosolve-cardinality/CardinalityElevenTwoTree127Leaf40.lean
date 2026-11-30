import CardinalityElevenTwoTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode127_40 : ShapeUnsat 11 elevenTwoShape127 elevenTwoFix127_40 := .leaf elevenTwoCombo127_40 (lpPass_from_binaryGeneric elevenTwoShape127 (shapeKnown 11 elevenTwoShape127) elevenTwoFix127_40 elevenTwoCombo127_40 elevenTwoMask127
    elevenTwoMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode127_40

end UnionClosedBoundary.FiniteMask
