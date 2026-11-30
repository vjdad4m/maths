import CardinalityElevenThreeTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode26_5 : ShapeUnsat 11 elevenThreeShape26 elevenThreeFix26_5 := .leaf elevenThreeCombo26_5 (lpPass_from_binaryGeneric elevenThreeShape26 (shapeKnown 11 elevenThreeShape26) elevenThreeFix26_5 elevenThreeCombo26_5 elevenThreeMask26
    elevenThreeMask26_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode26_5

end UnionClosedBoundary.FiniteMask
