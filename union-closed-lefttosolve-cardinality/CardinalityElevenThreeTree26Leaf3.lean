import CardinalityElevenThreeTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode26_3 : ShapeUnsat 11 elevenThreeShape26 elevenThreeFix26_3 := .leaf elevenThreeCombo26_3 (lpPass_from_binaryGeneric elevenThreeShape26 (shapeKnown 11 elevenThreeShape26) elevenThreeFix26_3 elevenThreeCombo26_3 elevenThreeMask26
    elevenThreeMask26_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode26_3

end UnionClosedBoundary.FiniteMask
