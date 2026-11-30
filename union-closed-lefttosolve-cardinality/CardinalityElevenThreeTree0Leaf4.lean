import CardinalityElevenThreeTree0Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode0_4 : ShapeUnsat 11 elevenThreeShape0 elevenThreeFix0_4 := .leaf elevenThreeCombo0_4 (lpPass_from_binaryGeneric elevenThreeShape0 (shapeKnown 11 elevenThreeShape0) elevenThreeFix0_4 elevenThreeCombo0_4 elevenThreeMask0
    elevenThreeMask0_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode0_4

end UnionClosedBoundary.FiniteMask
