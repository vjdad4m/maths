import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_15 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_15 := .leaf elevenTwoCombo121_15 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_15 elevenTwoCombo121_15 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_15

end UnionClosedBoundary.FiniteMask
