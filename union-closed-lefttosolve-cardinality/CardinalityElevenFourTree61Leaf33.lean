import CardinalityElevenFourTree61Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode61_33 : ShapeUnsat 11 elevenFourShape61 elevenFourFix61_33 := .leaf elevenFourCombo61_33 (lpPass_from_binaryGeneric elevenFourShape61 (shapeKnown 11 elevenFourShape61) elevenFourFix61_33 elevenFourCombo61_33 elevenFourMask61
    elevenFourMask61_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode61_33

end UnionClosedBoundary.FiniteMask
