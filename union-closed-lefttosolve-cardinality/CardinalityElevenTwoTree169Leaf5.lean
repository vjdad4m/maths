import CardinalityElevenTwoTree169Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode169_5 : ShapeUnsat 11 elevenTwoShape169 elevenTwoFix169_5 := .leaf elevenTwoCombo169_5 (lpPass_from_binaryGeneric elevenTwoShape169 (shapeKnown 11 elevenTwoShape169) elevenTwoFix169_5 elevenTwoCombo169_5 elevenTwoMask169
    elevenTwoMask169_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode169_5

end UnionClosedBoundary.FiniteMask
