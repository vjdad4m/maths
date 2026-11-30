import CardinalityElevenThreeTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode26_4 : ShapeUnsat 11 elevenThreeShape26 elevenThreeFix26_4 := .leaf elevenThreeCombo26_4 (lpPass_from_binaryGeneric elevenThreeShape26 (shapeKnown 11 elevenThreeShape26) elevenThreeFix26_4 elevenThreeCombo26_4 elevenThreeMask26
    elevenThreeMask26_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode26_4

end UnionClosedBoundary.FiniteMask
