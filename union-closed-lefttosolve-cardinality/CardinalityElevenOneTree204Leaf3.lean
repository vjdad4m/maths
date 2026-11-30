import CardinalityElevenOneTree204Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode204_3 : ShapeUnsat 11 elevenOneShape204 elevenOneFix204_3 := .leaf elevenOneCombo204_3 (lpPass_from_binaryGeneric elevenOneShape204 (shapeKnown 11 elevenOneShape204) elevenOneFix204_3 elevenOneCombo204_3 elevenOneMask204
    elevenOneMask204_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode204_3

end UnionClosedBoundary.FiniteMask
