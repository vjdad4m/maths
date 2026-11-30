import CardinalityElevenFourTree42Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode42_46 : ShapeUnsat 11 elevenFourShape42 elevenFourFix42_46 := .leaf elevenFourCombo42_46 (lpPass_from_binaryGeneric elevenFourShape42 (shapeKnown 11 elevenFourShape42) elevenFourFix42_46 elevenFourCombo42_46 elevenFourMask42
    elevenFourMask42_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode42_46

end UnionClosedBoundary.FiniteMask
