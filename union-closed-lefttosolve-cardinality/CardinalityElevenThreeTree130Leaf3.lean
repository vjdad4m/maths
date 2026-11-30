import CardinalityElevenThreeTree130Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode130_3 : ShapeUnsat 11 elevenThreeShape130 elevenThreeFix130_3 := .leaf elevenThreeCombo130_3 (lpPass_from_binaryGeneric elevenThreeShape130 (shapeKnown 11 elevenThreeShape130) elevenThreeFix130_3 elevenThreeCombo130_3 elevenThreeMask130
    elevenThreeMask130_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode130_3

end UnionClosedBoundary.FiniteMask
