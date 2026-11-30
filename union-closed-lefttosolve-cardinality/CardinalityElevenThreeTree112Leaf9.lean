import CardinalityElevenThreeTree112Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode112_9 : ShapeUnsat 11 elevenThreeShape112 elevenThreeFix112_9 := .leaf elevenThreeCombo112_9 (lpPass_from_binaryGeneric elevenThreeShape112 (shapeKnown 11 elevenThreeShape112) elevenThreeFix112_9 elevenThreeCombo112_9 elevenThreeMask112
    elevenThreeMask112_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode112_9

end UnionClosedBoundary.FiniteMask
