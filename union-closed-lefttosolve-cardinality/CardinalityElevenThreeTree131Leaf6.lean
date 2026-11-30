import CardinalityElevenThreeTree131Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode131_6 : ShapeUnsat 11 elevenThreeShape131 elevenThreeFix131_6 := .leaf elevenThreeCombo131_6 (lpPass_from_binaryGeneric elevenThreeShape131 (shapeKnown 11 elevenThreeShape131) elevenThreeFix131_6 elevenThreeCombo131_6 elevenThreeMask131
    elevenThreeMask131_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode131_6

end UnionClosedBoundary.FiniteMask
