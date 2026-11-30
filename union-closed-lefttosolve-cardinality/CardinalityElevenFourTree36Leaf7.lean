import CardinalityElevenFourTree36Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode36_7 : ShapeUnsat 11 elevenFourShape36 elevenFourFix36_7 := .leaf elevenFourCombo36_7 (lpPass_from_binaryGeneric elevenFourShape36 (shapeKnown 11 elevenFourShape36) elevenFourFix36_7 elevenFourCombo36_7 elevenFourMask36
    elevenFourMask36_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode36_7

end UnionClosedBoundary.FiniteMask
