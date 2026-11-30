import CardinalityElevenThreeTree73Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode73_9 : ShapeUnsat 11 elevenThreeShape73 elevenThreeFix73_9 := .leaf elevenThreeCombo73_9 (lpPass_from_binaryGeneric elevenThreeShape73 (shapeKnown 11 elevenThreeShape73) elevenThreeFix73_9 elevenThreeCombo73_9 elevenThreeMask73
    elevenThreeMask73_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode73_9

end UnionClosedBoundary.FiniteMask
