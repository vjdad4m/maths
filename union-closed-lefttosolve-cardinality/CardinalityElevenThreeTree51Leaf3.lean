import CardinalityElevenThreeTree51Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode51_3 : ShapeUnsat 11 elevenThreeShape51 elevenThreeFix51_3 := .leaf elevenThreeCombo51_3 (lpPass_from_binaryGeneric elevenThreeShape51 (shapeKnown 11 elevenThreeShape51) elevenThreeFix51_3 elevenThreeCombo51_3 elevenThreeMask51
    elevenThreeMask51_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode51_3

end UnionClosedBoundary.FiniteMask
