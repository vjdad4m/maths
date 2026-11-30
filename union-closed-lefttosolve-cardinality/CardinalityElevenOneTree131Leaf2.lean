import CardinalityElevenOneTree131Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode131_2 : ShapeUnsat 11 elevenOneShape131 elevenOneFix131_2 := .leaf elevenOneCombo131_2 (lpPass_from_binaryGeneric elevenOneShape131 (shapeKnown 11 elevenOneShape131) elevenOneFix131_2 elevenOneCombo131_2 elevenOneMask131
    elevenOneMask131_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode131_2

end UnionClosedBoundary.FiniteMask
