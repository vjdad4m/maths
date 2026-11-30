import CardinalityElevenThreeTree132Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode132_8 : ShapeUnsat 11 elevenThreeShape132 elevenThreeFix132_8 := .leaf elevenThreeCombo132_8 (lpPass_from_binaryGeneric elevenThreeShape132 (shapeKnown 11 elevenThreeShape132) elevenThreeFix132_8 elevenThreeCombo132_8 elevenThreeMask132
    elevenThreeMask132_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode132_8

end UnionClosedBoundary.FiniteMask
