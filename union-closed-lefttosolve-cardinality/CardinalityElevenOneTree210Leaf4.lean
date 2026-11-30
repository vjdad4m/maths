import CardinalityElevenOneTree210Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode210_4 : ShapeUnsat 11 elevenOneShape210 elevenOneFix210_4 := .leaf elevenOneCombo210_4 (lpPass_from_binaryGeneric elevenOneShape210 (shapeKnown 11 elevenOneShape210) elevenOneFix210_4 elevenOneCombo210_4 elevenOneMask210
    elevenOneMask210_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode210_4

end UnionClosedBoundary.FiniteMask
