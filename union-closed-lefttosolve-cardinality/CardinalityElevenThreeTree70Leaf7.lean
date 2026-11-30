import CardinalityElevenThreeTree70Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode70_7 : ShapeUnsat 11 elevenThreeShape70 elevenThreeFix70_7 := .leaf elevenThreeCombo70_7 (lpPass_from_binaryGeneric elevenThreeShape70 (shapeKnown 11 elevenThreeShape70) elevenThreeFix70_7 elevenThreeCombo70_7 elevenThreeMask70
    elevenThreeMask70_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode70_7

end UnionClosedBoundary.FiniteMask
