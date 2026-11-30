import CardinalityElevenTwoTree43Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode43_4 : ShapeUnsat 11 elevenTwoShape43 elevenTwoFix43_4 := .leaf elevenTwoCombo43_4 (lpPass_from_binaryGeneric elevenTwoShape43 (shapeKnown 11 elevenTwoShape43) elevenTwoFix43_4 elevenTwoCombo43_4 elevenTwoMask43
    elevenTwoMask43_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode43_4

end UnionClosedBoundary.FiniteMask
