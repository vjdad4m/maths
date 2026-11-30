import CardinalityElevenTwoTree95Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode95_9 : ShapeUnsat 11 elevenTwoShape95 elevenTwoFix95_9 := .leaf elevenTwoCombo95_9 (lpPass_from_binaryGeneric elevenTwoShape95 (shapeKnown 11 elevenTwoShape95) elevenTwoFix95_9 elevenTwoCombo95_9 elevenTwoMask95
    elevenTwoMask95_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode95_9

end UnionClosedBoundary.FiniteMask
