import CardinalityElevenThreeTree0Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode0_5 : ShapeUnsat 11 elevenThreeShape0 elevenThreeFix0_5 := .leaf elevenThreeCombo0_5 (lpPass_from_binaryGeneric elevenThreeShape0 (shapeKnown 11 elevenThreeShape0) elevenThreeFix0_5 elevenThreeCombo0_5 elevenThreeMask0
    elevenThreeMask0_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode0_5

end UnionClosedBoundary.FiniteMask
