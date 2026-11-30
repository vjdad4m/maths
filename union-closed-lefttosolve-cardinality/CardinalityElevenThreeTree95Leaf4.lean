import CardinalityElevenThreeTree95Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode95_4 : ShapeUnsat 11 elevenThreeShape95 elevenThreeFix95_4 := .leaf elevenThreeCombo95_4 (lpPass_from_binaryGeneric elevenThreeShape95 (shapeKnown 11 elevenThreeShape95) elevenThreeFix95_4 elevenThreeCombo95_4 elevenThreeMask95
    elevenThreeMask95_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode95_4

end UnionClosedBoundary.FiniteMask
