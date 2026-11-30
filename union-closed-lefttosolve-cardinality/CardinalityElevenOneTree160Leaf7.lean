import CardinalityElevenOneTree160Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode160_7 : ShapeUnsat 11 elevenOneShape160 elevenOneFix160_7 := .leaf elevenOneCombo160_7 (lpPass_from_binaryGeneric elevenOneShape160 (shapeKnown 11 elevenOneShape160) elevenOneFix160_7 elevenOneCombo160_7 elevenOneMask160
    elevenOneMask160_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode160_7

end UnionClosedBoundary.FiniteMask
