import CardinalityElevenFourTree61Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode61_31 : ShapeUnsat 11 elevenFourShape61 elevenFourFix61_31 := .leaf elevenFourCombo61_31 (lpPass_from_binaryGeneric elevenFourShape61 (shapeKnown 11 elevenFourShape61) elevenFourFix61_31 elevenFourCombo61_31 elevenFourMask61
    elevenFourMask61_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode61_31

end UnionClosedBoundary.FiniteMask
