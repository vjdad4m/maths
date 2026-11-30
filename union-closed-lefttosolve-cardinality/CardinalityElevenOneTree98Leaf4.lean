import CardinalityElevenOneTree98Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode98_4 : ShapeUnsat 11 elevenOneShape98 elevenOneFix98_4 := .leaf elevenOneCombo98_4 (lpPass_from_binaryGeneric elevenOneShape98 (shapeKnown 11 elevenOneShape98) elevenOneFix98_4 elevenOneCombo98_4 elevenOneMask98
    elevenOneMask98_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode98_4

end UnionClosedBoundary.FiniteMask
