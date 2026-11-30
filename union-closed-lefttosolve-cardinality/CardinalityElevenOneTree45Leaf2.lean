import CardinalityElevenOneTree45Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode45_2 : ShapeUnsat 11 elevenOneShape45 elevenOneFix45_2 := .leaf elevenOneCombo45_2 (lpPass_from_binaryGeneric elevenOneShape45 (shapeKnown 11 elevenOneShape45) elevenOneFix45_2 elevenOneCombo45_2 elevenOneMask45
    elevenOneMask45_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode45_2

end UnionClosedBoundary.FiniteMask
