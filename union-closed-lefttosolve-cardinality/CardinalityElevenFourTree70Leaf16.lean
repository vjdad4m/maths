import CardinalityElevenFourTree70Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode70_16 : ShapeUnsat 11 elevenFourShape70 elevenFourFix70_16 := .leaf elevenFourCombo70_16 (lpPass_from_binaryGeneric elevenFourShape70 (shapeKnown 11 elevenFourShape70) elevenFourFix70_16 elevenFourCombo70_16 elevenFourMask70
    elevenFourMask70_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode70_16

end UnionClosedBoundary.FiniteMask
