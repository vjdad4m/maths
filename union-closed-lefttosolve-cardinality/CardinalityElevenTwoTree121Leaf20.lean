import CardinalityElevenTwoTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode121_20 : ShapeUnsat 11 elevenTwoShape121 elevenTwoFix121_20 := .leaf elevenTwoCombo121_20 (lpPass_from_binaryGeneric elevenTwoShape121 (shapeKnown 11 elevenTwoShape121) elevenTwoFix121_20 elevenTwoCombo121_20 elevenTwoMask121
    elevenTwoMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode121_20

end UnionClosedBoundary.FiniteMask
