import CardinalityElevenThreeTree130Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode130_2 : ShapeUnsat 11 elevenThreeShape130 elevenThreeFix130_2 := .leaf elevenThreeCombo130_2 (lpPass_from_binaryGeneric elevenThreeShape130 (shapeKnown 11 elevenThreeShape130) elevenThreeFix130_2 elevenThreeCombo130_2 elevenThreeMask130
    elevenThreeMask130_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode130_2

end UnionClosedBoundary.FiniteMask
