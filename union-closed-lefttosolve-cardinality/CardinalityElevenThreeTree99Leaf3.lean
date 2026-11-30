import CardinalityElevenThreeTree99Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode99_3 : ShapeUnsat 11 elevenThreeShape99 elevenThreeFix99_3 := .leaf elevenThreeCombo99_3 (lpPass_from_binaryGeneric elevenThreeShape99 (shapeKnown 11 elevenThreeShape99) elevenThreeFix99_3 elevenThreeCombo99_3 elevenThreeMask99
    elevenThreeMask99_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode99_3

end UnionClosedBoundary.FiniteMask
