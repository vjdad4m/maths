import CardinalityElevenThreeTree135Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode135_7 : ShapeUnsat 11 elevenThreeShape135 elevenThreeFix135_7 := .leaf elevenThreeCombo135_7 (lpPass_from_binaryGeneric elevenThreeShape135 (shapeKnown 11 elevenThreeShape135) elevenThreeFix135_7 elevenThreeCombo135_7 elevenThreeMask135
    elevenThreeMask135_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode135_7

end UnionClosedBoundary.FiniteMask
