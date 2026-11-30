import CardinalityElevenOneTree121Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode121_6 : ShapeUnsat 11 elevenOneShape121 elevenOneFix121_6 := .leaf elevenOneCombo121_6 (lpPass_from_binaryGeneric elevenOneShape121 (shapeKnown 11 elevenOneShape121) elevenOneFix121_6 elevenOneCombo121_6 elevenOneMask121
    elevenOneMask121_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode121_6

end UnionClosedBoundary.FiniteMask
