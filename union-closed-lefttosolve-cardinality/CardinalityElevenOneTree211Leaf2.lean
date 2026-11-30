import CardinalityElevenOneTree211Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode211_2 : ShapeUnsat 11 elevenOneShape211 elevenOneFix211_2 := .leaf elevenOneCombo211_2 (lpPass_from_binaryGeneric elevenOneShape211 (shapeKnown 11 elevenOneShape211) elevenOneFix211_2 elevenOneCombo211_2 elevenOneMask211
    elevenOneMask211_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode211_2

end UnionClosedBoundary.FiniteMask
