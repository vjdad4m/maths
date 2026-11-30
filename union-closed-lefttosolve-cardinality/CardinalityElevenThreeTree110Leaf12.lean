import CardinalityElevenThreeTree110Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode110_12 : ShapeUnsat 11 elevenThreeShape110 elevenThreeFix110_12 := .leaf elevenThreeCombo110_12 (lpPass_from_binaryGeneric elevenThreeShape110 (shapeKnown 11 elevenThreeShape110) elevenThreeFix110_12 elevenThreeCombo110_12 elevenThreeMask110
    elevenThreeMask110_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode110_12

end UnionClosedBoundary.FiniteMask
