import CardinalityElevenThreeTree63Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode63_2 : ShapeUnsat 11 elevenThreeShape63 elevenThreeFix63_2 := .leaf elevenThreeCombo63_2 (lpPass_from_binaryGeneric elevenThreeShape63 (shapeKnown 11 elevenThreeShape63) elevenThreeFix63_2 elevenThreeCombo63_2 elevenThreeMask63
    elevenThreeMask63_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode63_2

end UnionClosedBoundary.FiniteMask
