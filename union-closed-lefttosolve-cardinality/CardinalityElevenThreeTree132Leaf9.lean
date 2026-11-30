import CardinalityElevenThreeTree132Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode132_9 : ShapeUnsat 11 elevenThreeShape132 elevenThreeFix132_9 := .leaf elevenThreeCombo132_9 (lpPass_from_binaryGeneric elevenThreeShape132 (shapeKnown 11 elevenThreeShape132) elevenThreeFix132_9 elevenThreeCombo132_9 elevenThreeMask132
    elevenThreeMask132_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode132_9

end UnionClosedBoundary.FiniteMask
