import CardinalityElevenOneTree98Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode98_5 : ShapeUnsat 11 elevenOneShape98 elevenOneFix98_5 := .leaf elevenOneCombo98_5 (lpPass_from_binaryGeneric elevenOneShape98 (shapeKnown 11 elevenOneShape98) elevenOneFix98_5 elevenOneCombo98_5 elevenOneMask98
    elevenOneMask98_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode98_5

end UnionClosedBoundary.FiniteMask
