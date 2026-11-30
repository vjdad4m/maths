import CardinalityElevenTwoTree169Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode169_4 : ShapeUnsat 11 elevenTwoShape169 elevenTwoFix169_4 := .leaf elevenTwoCombo169_4 (lpPass_from_binaryGeneric elevenTwoShape169 (shapeKnown 11 elevenTwoShape169) elevenTwoFix169_4 elevenTwoCombo169_4 elevenTwoMask169
    elevenTwoMask169_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode169_4

end UnionClosedBoundary.FiniteMask
