import CardinalityElevenOneTree192Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode192_5 : ShapeUnsat 11 elevenOneShape192 elevenOneFix192_5 := .leaf elevenOneCombo192_5 (lpPass_from_binaryGeneric elevenOneShape192 (shapeKnown 11 elevenOneShape192) elevenOneFix192_5 elevenOneCombo192_5 elevenOneMask192
    elevenOneMask192_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode192_5

end UnionClosedBoundary.FiniteMask
