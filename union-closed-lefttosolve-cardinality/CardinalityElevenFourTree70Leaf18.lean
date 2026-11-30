import CardinalityElevenFourTree70Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode70_18 : ShapeUnsat 11 elevenFourShape70 elevenFourFix70_18 := .leaf elevenFourCombo70_18 (lpPass_from_binaryGeneric elevenFourShape70 (shapeKnown 11 elevenFourShape70) elevenFourFix70_18 elevenFourCombo70_18 elevenFourMask70
    elevenFourMask70_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode70_18

end UnionClosedBoundary.FiniteMask
