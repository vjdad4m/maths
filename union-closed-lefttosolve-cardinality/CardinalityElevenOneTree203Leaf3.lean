import CardinalityElevenOneTree203Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode203_3 : ShapeUnsat 11 elevenOneShape203 elevenOneFix203_3 := .leaf elevenOneCombo203_3 (lpPass_from_binaryGeneric elevenOneShape203 (shapeKnown 11 elevenOneShape203) elevenOneFix203_3 elevenOneCombo203_3 elevenOneMask203
    elevenOneMask203_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode203_3

end UnionClosedBoundary.FiniteMask
