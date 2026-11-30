import CardinalityElevenOneTree211Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode211_3 : ShapeUnsat 11 elevenOneShape211 elevenOneFix211_3 := .leaf elevenOneCombo211_3 (lpPass_from_binaryGeneric elevenOneShape211 (shapeKnown 11 elevenOneShape211) elevenOneFix211_3 elevenOneCombo211_3 elevenOneMask211
    elevenOneMask211_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode211_3

end UnionClosedBoundary.FiniteMask
