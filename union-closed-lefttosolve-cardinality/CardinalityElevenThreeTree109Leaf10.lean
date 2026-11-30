import CardinalityElevenThreeTree109Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode109_10 : ShapeUnsat 11 elevenThreeShape109 elevenThreeFix109_10 := .leaf elevenThreeCombo109_10 (lpPass_from_binaryGeneric elevenThreeShape109 (shapeKnown 11 elevenThreeShape109) elevenThreeFix109_10 elevenThreeCombo109_10 elevenThreeMask109
    elevenThreeMask109_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode109_10

end UnionClosedBoundary.FiniteMask
