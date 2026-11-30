import CardinalityElevenThreeTree99Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode99_5 : ShapeUnsat 11 elevenThreeShape99 elevenThreeFix99_5 := .leaf elevenThreeCombo99_5 (lpPass_from_binaryGeneric elevenThreeShape99 (shapeKnown 11 elevenThreeShape99) elevenThreeFix99_5 elevenThreeCombo99_5 elevenThreeMask99
    elevenThreeMask99_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode99_5

end UnionClosedBoundary.FiniteMask
