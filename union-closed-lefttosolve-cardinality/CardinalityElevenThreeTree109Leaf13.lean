import CardinalityElevenThreeTree109Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode109_13 : ShapeUnsat 11 elevenThreeShape109 elevenThreeFix109_13 := .leaf elevenThreeCombo109_13 (lpPass_from_binaryGeneric elevenThreeShape109 (shapeKnown 11 elevenThreeShape109) elevenThreeFix109_13 elevenThreeCombo109_13 elevenThreeMask109
    elevenThreeMask109_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode109_13

end UnionClosedBoundary.FiniteMask
