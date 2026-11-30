import CardinalityElevenThreeTree74Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode74_5 : ShapeUnsat 11 elevenThreeShape74 elevenThreeFix74_5 := .leaf elevenThreeCombo74_5 (lpPass_from_binaryGeneric elevenThreeShape74 (shapeKnown 11 elevenThreeShape74) elevenThreeFix74_5 elevenThreeCombo74_5 elevenThreeMask74
    elevenThreeMask74_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode74_5

end UnionClosedBoundary.FiniteMask
