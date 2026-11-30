import CardinalityElevenThreeTree126Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode126_4 : ShapeUnsat 11 elevenThreeShape126 elevenThreeFix126_4 := .leaf elevenThreeCombo126_4 (lpPass_from_binaryGeneric elevenThreeShape126 (shapeKnown 11 elevenThreeShape126) elevenThreeFix126_4 elevenThreeCombo126_4 elevenThreeMask126
    elevenThreeMask126_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode126_4

end UnionClosedBoundary.FiniteMask
