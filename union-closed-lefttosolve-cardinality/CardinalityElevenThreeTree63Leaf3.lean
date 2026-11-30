import CardinalityElevenThreeTree63Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode63_3 : ShapeUnsat 11 elevenThreeShape63 elevenThreeFix63_3 := .leaf elevenThreeCombo63_3 (lpPass_from_binaryGeneric elevenThreeShape63 (shapeKnown 11 elevenThreeShape63) elevenThreeFix63_3 elevenThreeCombo63_3 elevenThreeMask63
    elevenThreeMask63_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode63_3

end UnionClosedBoundary.FiniteMask
