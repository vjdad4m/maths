import CardinalityElevenThreeTree132Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode132_6 : ShapeUnsat 11 elevenThreeShape132 elevenThreeFix132_6 := .leaf elevenThreeCombo132_6 (lpPass_from_binaryGeneric elevenThreeShape132 (shapeKnown 11 elevenThreeShape132) elevenThreeFix132_6 elevenThreeCombo132_6 elevenThreeMask132
    elevenThreeMask132_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode132_6

end UnionClosedBoundary.FiniteMask
