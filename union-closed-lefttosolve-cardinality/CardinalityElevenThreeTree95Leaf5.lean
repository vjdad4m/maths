import CardinalityElevenThreeTree95Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode95_5 : ShapeUnsat 11 elevenThreeShape95 elevenThreeFix95_5 := .leaf elevenThreeCombo95_5 (lpPass_from_binaryGeneric elevenThreeShape95 (shapeKnown 11 elevenThreeShape95) elevenThreeFix95_5 elevenThreeCombo95_5 elevenThreeMask95
    elevenThreeMask95_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode95_5

end UnionClosedBoundary.FiniteMask
