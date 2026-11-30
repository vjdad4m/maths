import CardinalityElevenOneTree20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode20_11 : ShapeUnsat 11 elevenOneShape20 elevenOneFix20_11 := .leaf elevenOneCombo20_11 (lpPass_from_binaryGeneric elevenOneShape20 (shapeKnown 11 elevenOneShape20) elevenOneFix20_11 elevenOneCombo20_11 elevenOneMask20
    elevenOneMask20_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode20_11

end UnionClosedBoundary.FiniteMask
