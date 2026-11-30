import CardinalityElevenThreeTree70Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode70_5 : ShapeUnsat 11 elevenThreeShape70 elevenThreeFix70_5 := .leaf elevenThreeCombo70_5 (lpPass_from_binaryGeneric elevenThreeShape70 (shapeKnown 11 elevenThreeShape70) elevenThreeFix70_5 elevenThreeCombo70_5 elevenThreeMask70
    elevenThreeMask70_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode70_5

end UnionClosedBoundary.FiniteMask
