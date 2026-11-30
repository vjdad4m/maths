import CardinalityElevenThreeTree135Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode135_9 : ShapeUnsat 11 elevenThreeShape135 elevenThreeFix135_9 := .leaf elevenThreeCombo135_9 (lpPass_from_binaryGeneric elevenThreeShape135 (shapeKnown 11 elevenThreeShape135) elevenThreeFix135_9 elevenThreeCombo135_9 elevenThreeMask135
    elevenThreeMask135_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode135_9

end UnionClosedBoundary.FiniteMask
