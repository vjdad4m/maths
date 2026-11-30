import CardinalityElevenFourTree36Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode36_11 : ShapeUnsat 11 elevenFourShape36 elevenFourFix36_11 := .leaf elevenFourCombo36_11 (lpPass_from_binaryGeneric elevenFourShape36 (shapeKnown 11 elevenFourShape36) elevenFourFix36_11 elevenFourCombo36_11 elevenFourMask36
    elevenFourMask36_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode36_11

end UnionClosedBoundary.FiniteMask
