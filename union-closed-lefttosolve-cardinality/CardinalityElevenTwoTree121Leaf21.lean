import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_21 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_21 := .leaf elevenTwoCombo121_21 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_21 elevenTwoCombo121_21 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_21

end UnionClosedBoundary.FiniteMask
