import CardinalityElevenOneTree203Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode203_5 : ShapeUnsat 11 elevenOneShape203 elevenOneFix203_5 := .leaf elevenOneCombo203_5 (lpPass_from_binaryGeneric elevenOneShape203 (shapeKnown 11 elevenOneShape203) elevenOneFix203_5 elevenOneCombo203_5 elevenOneMask203
    elevenOneMask203_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode203_5

end UnionClosedBoundary.FiniteMask
