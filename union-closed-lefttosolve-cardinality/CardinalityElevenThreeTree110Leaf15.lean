import CardinalityElevenThreeTree110Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode110_15 : ShapeUnsat 11 elevenThreeShape110 elevenThreeFix110_15 := .leaf elevenThreeCombo110_15 (lpPass_from_binaryGeneric elevenThreeShape110 (shapeKnown 11 elevenThreeShape110) elevenThreeFix110_15 elevenThreeCombo110_15 elevenThreeMask110
    elevenThreeMask110_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode110_15

end UnionClosedBoundary.FiniteMask
