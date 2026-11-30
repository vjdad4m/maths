import CardinalityElevenOneTree98Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode98_6 : ShapeUnsat 11 elevenOneShape98 elevenOneFix98_6 := .leaf elevenOneCombo98_6 (lpPass_from_binaryGeneric elevenOneShape98 (shapeKnown 11 elevenOneShape98) elevenOneFix98_6 elevenOneCombo98_6 elevenOneMask98
    elevenOneMask98_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode98_6

end UnionClosedBoundary.FiniteMask
