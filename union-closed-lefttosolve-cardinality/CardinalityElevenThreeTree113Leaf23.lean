import CardinalityElevenThreeTree113Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode113_23 : ShapeUnsat 11 elevenThreeShape113 elevenThreeFix113_23 := .leaf elevenThreeCombo113_23 (lpPass_from_binaryGeneric elevenThreeShape113 (shapeKnown 11 elevenThreeShape113) elevenThreeFix113_23 elevenThreeCombo113_23 elevenThreeMask113
    elevenThreeMask113_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode113_23

end UnionClosedBoundary.FiniteMask
