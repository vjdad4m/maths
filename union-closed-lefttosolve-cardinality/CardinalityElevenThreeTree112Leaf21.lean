import CardinalityElevenThreeTree112Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode112_21 : ShapeUnsat 11 elevenThreeShape112 elevenThreeFix112_21 := .leaf elevenThreeCombo112_21 (lpPass_from_binaryGeneric elevenThreeShape112 (shapeKnown 11 elevenThreeShape112) elevenThreeFix112_21 elevenThreeCombo112_21 elevenThreeMask112
    elevenThreeMask112_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode112_21

end UnionClosedBoundary.FiniteMask
