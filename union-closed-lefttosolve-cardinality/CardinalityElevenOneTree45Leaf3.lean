import CardinalityElevenOneTree45Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode45_3 : ShapeUnsat 11 elevenOneShape45 elevenOneFix45_3 := .leaf elevenOneCombo45_3 (lpPass_from_binaryGeneric elevenOneShape45 (shapeKnown 11 elevenOneShape45) elevenOneFix45_3 elevenOneCombo45_3 elevenOneMask45
    elevenOneMask45_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode45_3

end UnionClosedBoundary.FiniteMask
