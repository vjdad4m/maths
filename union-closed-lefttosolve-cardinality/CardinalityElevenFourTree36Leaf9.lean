import CardinalityElevenFourTree36Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode36_9 : ShapeUnsat 11 elevenFourShape36 elevenFourFix36_9 := .leaf elevenFourCombo36_9 (lpPass_from_binaryGeneric elevenFourShape36 (shapeKnown 11 elevenFourShape36) elevenFourFix36_9 elevenFourCombo36_9 elevenFourMask36
    elevenFourMask36_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode36_9

end UnionClosedBoundary.FiniteMask
