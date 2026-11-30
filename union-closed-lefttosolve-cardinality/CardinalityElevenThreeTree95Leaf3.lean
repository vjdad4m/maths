import CardinalityElevenThreeTree95Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode95_3 : ShapeUnsat 11 elevenThreeShape95 elevenThreeFix95_3 := .leaf elevenThreeCombo95_3 (lpPass_from_binaryGeneric elevenThreeShape95 (shapeKnown 11 elevenThreeShape95) elevenThreeFix95_3 elevenThreeCombo95_3 elevenThreeMask95
    elevenThreeMask95_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode95_3

end UnionClosedBoundary.FiniteMask
