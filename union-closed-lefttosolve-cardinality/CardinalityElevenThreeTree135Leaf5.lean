import CardinalityElevenThreeTree135Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode135_5 : ShapeUnsat 11 elevenThreeShape135 elevenThreeFix135_5 := .leaf elevenThreeCombo135_5 (lpPass_from_binaryGeneric elevenThreeShape135 (shapeKnown 11 elevenThreeShape135) elevenThreeFix135_5 elevenThreeCombo135_5 elevenThreeMask135
    elevenThreeMask135_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode135_5

end UnionClosedBoundary.FiniteMask
