import CardinalityElevenThreeTree20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode20_19 : ShapeUnsat 11 elevenThreeShape20 elevenThreeFix20_19 := .leaf elevenThreeCombo20_19 (lpPass_from_binaryGeneric elevenThreeShape20 (shapeKnown 11 elevenThreeShape20) elevenThreeFix20_19 elevenThreeCombo20_19 elevenThreeMask20
    elevenThreeMask20_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode20_19

end UnionClosedBoundary.FiniteMask
