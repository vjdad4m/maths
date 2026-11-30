import CardinalityElevenOneTree20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode20_12 : ShapeUnsat 11 elevenOneShape20 elevenOneFix20_12 := .leaf elevenOneCombo20_12 (lpPass_from_binaryGeneric elevenOneShape20 (shapeKnown 11 elevenOneShape20) elevenOneFix20_12 elevenOneCombo20_12 elevenOneMask20
    elevenOneMask20_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode20_12

end UnionClosedBoundary.FiniteMask
