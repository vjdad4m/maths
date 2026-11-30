import CardinalityElevenThreeTree110Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode110_10 : ShapeUnsat 11 elevenThreeShape110 elevenThreeFix110_10 := .leaf elevenThreeCombo110_10 (lpPass_from_binaryGeneric elevenThreeShape110 (shapeKnown 11 elevenThreeShape110) elevenThreeFix110_10 elevenThreeCombo110_10 elevenThreeMask110
    elevenThreeMask110_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode110_10

end UnionClosedBoundary.FiniteMask
