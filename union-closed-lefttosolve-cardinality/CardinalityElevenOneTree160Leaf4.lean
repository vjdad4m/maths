import CardinalityElevenOneTree160Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode160_4 : ShapeUnsat 11 elevenOneShape160 elevenOneFix160_4 := .leaf elevenOneCombo160_4 (lpPass_from_binaryGeneric elevenOneShape160 (shapeKnown 11 elevenOneShape160) elevenOneFix160_4 elevenOneCombo160_4 elevenOneMask160
    elevenOneMask160_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode160_4

end UnionClosedBoundary.FiniteMask
