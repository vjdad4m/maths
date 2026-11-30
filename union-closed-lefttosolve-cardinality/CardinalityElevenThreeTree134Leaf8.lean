import CardinalityElevenThreeTree134Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode134_8 : ShapeUnsat 11 elevenThreeShape134 elevenThreeFix134_8 := .leaf elevenThreeCombo134_8 (lpPass_from_binaryGeneric elevenThreeShape134 (shapeKnown 11 elevenThreeShape134) elevenThreeFix134_8 elevenThreeCombo134_8 elevenThreeMask134
    elevenThreeMask134_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode134_8

end UnionClosedBoundary.FiniteMask
