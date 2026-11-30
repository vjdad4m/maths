import CardinalityElevenThreeTree132Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode132_7 : ShapeUnsat 11 elevenThreeShape132 elevenThreeFix132_7 := .leaf elevenThreeCombo132_7 (lpPass_from_binaryGeneric elevenThreeShape132 (shapeKnown 11 elevenThreeShape132) elevenThreeFix132_7 elevenThreeCombo132_7 elevenThreeMask132
    elevenThreeMask132_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode132_7

end UnionClosedBoundary.FiniteMask
