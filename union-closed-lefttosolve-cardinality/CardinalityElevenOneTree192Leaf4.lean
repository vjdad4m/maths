import CardinalityElevenOneTree192Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode192_4 : ShapeUnsat 11 elevenOneShape192 elevenOneFix192_4 := .leaf elevenOneCombo192_4 (lpPass_from_binaryGeneric elevenOneShape192 (shapeKnown 11 elevenOneShape192) elevenOneFix192_4 elevenOneCombo192_4 elevenOneMask192
    elevenOneMask192_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode192_4

end UnionClosedBoundary.FiniteMask
