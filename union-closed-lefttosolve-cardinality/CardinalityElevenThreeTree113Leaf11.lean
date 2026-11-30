import CardinalityElevenThreeTree113Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode113_11 : ShapeUnsat 11 elevenThreeShape113 elevenThreeFix113_11 := .leaf elevenThreeCombo113_11 (lpPass_from_binaryGeneric elevenThreeShape113 (shapeKnown 11 elevenThreeShape113) elevenThreeFix113_11 elevenThreeCombo113_11 elevenThreeMask113
    elevenThreeMask113_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode113_11

end UnionClosedBoundary.FiniteMask
