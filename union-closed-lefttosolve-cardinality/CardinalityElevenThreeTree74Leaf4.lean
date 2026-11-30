import CardinalityElevenThreeTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode74_4 : ShapeUnsat 11 elevenThreeShape74 elevenThreeFix74_4 := .leaf elevenThreeCombo74_4 (lpPass_from_binaryGeneric elevenThreeShape74 (shapeKnown 11 elevenThreeShape74) elevenThreeFix74_4 elevenThreeCombo74_4 elevenThreeMask74
    elevenThreeMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode74_4

end UnionClosedBoundary.FiniteMask
