import CardinalityElevenOneTree20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode20_17 : ShapeUnsat 11 elevenOneShape20 elevenOneFix20_17 := .leaf elevenOneCombo20_17 (lpPass_from_binaryGeneric elevenOneShape20 (shapeKnown 11 elevenOneShape20) elevenOneFix20_17 elevenOneCombo20_17 elevenOneMask20
    elevenOneMask20_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode20_17

end UnionClosedBoundary.FiniteMask
