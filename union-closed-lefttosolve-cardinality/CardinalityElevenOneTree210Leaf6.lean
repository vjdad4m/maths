import CardinalityElevenOneTree210Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode210_6 : ShapeUnsat 11 elevenOneShape210 elevenOneFix210_6 := .leaf elevenOneCombo210_6 (lpPass_from_binaryGeneric elevenOneShape210 (shapeKnown 11 elevenOneShape210) elevenOneFix210_6 elevenOneCombo210_6 elevenOneMask210
    elevenOneMask210_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode210_6

end UnionClosedBoundary.FiniteMask
