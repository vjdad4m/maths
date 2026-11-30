import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_8 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_8 := .leaf elevenTwoCombo121_8 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_8 elevenTwoCombo121_8 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_8

end UnionClosedBoundary.FiniteMask
