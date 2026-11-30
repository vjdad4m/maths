import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_10 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_10 := .leaf elevenTwoCombo121_10 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_10 elevenTwoCombo121_10 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_10

end UnionClosedBoundary.FiniteMask
