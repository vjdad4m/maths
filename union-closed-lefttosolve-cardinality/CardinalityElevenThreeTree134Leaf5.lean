import CardinalityElevenThreeTree134Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode134_5 : ShapeUnsat 11 elevenThreeShape134 elevenThreeFix134_5 := .leaf elevenThreeCombo134_5 (lpPass_from_binaryGeneric elevenThreeShape134 (shapeKnown 11 elevenThreeShape134) elevenThreeFix134_5 elevenThreeCombo134_5 elevenThreeMask134
    elevenThreeMask134_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode134_5

end UnionClosedBoundary.FiniteMask
