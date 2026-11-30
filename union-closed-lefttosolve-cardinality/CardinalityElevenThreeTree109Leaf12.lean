import CardinalityElevenThreeTree109Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode109_12 : ShapeUnsat 11 elevenThreeShape109 elevenThreeFix109_12 := .leaf elevenThreeCombo109_12 (lpPass_from_binaryGeneric elevenThreeShape109 (shapeKnown 11 elevenThreeShape109) elevenThreeFix109_12 elevenThreeCombo109_12 elevenThreeMask109
    elevenThreeMask109_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode109_12

end UnionClosedBoundary.FiniteMask
