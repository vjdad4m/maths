import CardinalityElevenThreeTree113Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode113_7 : ShapeUnsat 11 elevenThreeShape113 elevenThreeFix113_7 := .leaf elevenThreeCombo113_7 (lpPass_from_binaryGeneric elevenThreeShape113 (shapeKnown 11 elevenThreeShape113) elevenThreeFix113_7 elevenThreeCombo113_7 elevenThreeMask113
    elevenThreeMask113_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode113_7

end UnionClosedBoundary.FiniteMask
