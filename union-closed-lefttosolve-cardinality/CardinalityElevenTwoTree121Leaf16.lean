import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_16 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_16 := .leaf elevenTwoCombo121_16 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_16 elevenTwoCombo121_16 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_16

end UnionClosedBoundary.FiniteMask
