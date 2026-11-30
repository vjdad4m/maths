import CardinalityElevenFourTree42Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode42_14 : ShapeUnsat 11 elevenFourShape42 elevenFourFix42_14 := .leaf elevenFourCombo42_14 (lpPass_from_binaryGeneric elevenFourShape42 (shapeKnown 11 elevenFourShape42) elevenFourFix42_14 elevenFourCombo42_14 elevenFourMask42
    elevenFourMask42_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode42_14

end UnionClosedBoundary.FiniteMask
