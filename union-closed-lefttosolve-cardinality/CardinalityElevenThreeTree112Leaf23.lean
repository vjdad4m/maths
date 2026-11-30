import CardinalityElevenThreeTree112Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode112_23 : ShapeUnsat 11 elevenThreeShape112 elevenThreeFix112_23 := .leaf elevenThreeCombo112_23 (lpPass_from_binaryGeneric elevenThreeShape112 (shapeKnown 11 elevenThreeShape112) elevenThreeFix112_23 elevenThreeCombo112_23 elevenThreeMask112
    elevenThreeMask112_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode112_23

end UnionClosedBoundary.FiniteMask
