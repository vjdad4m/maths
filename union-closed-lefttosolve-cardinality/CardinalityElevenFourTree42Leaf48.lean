import CardinalityElevenFourTree42Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode42_48 : ShapeUnsat 11 elevenFourShape42 elevenFourFix42_48 := .leaf elevenFourCombo42_48 (lpPass_from_binaryGeneric elevenFourShape42 (shapeKnown 11 elevenFourShape42) elevenFourFix42_48 elevenFourCombo42_48 elevenFourMask42
    elevenFourMask42_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode42_48

end UnionClosedBoundary.FiniteMask
