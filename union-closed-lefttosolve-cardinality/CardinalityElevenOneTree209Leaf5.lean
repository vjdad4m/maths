import CardinalityElevenOneTree209Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode209_5 : ShapeUnsat 11 elevenOneShape209 elevenOneFix209_5 := .leaf elevenOneCombo209_5 (lpPass_from_binaryGeneric elevenOneShape209 (shapeKnown 11 elevenOneShape209) elevenOneFix209_5 elevenOneCombo209_5 elevenOneMask209
    elevenOneMask209_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode209_5

end UnionClosedBoundary.FiniteMask
