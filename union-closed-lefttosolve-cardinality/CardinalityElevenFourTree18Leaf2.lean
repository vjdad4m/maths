import CardinalityElevenFourTree18Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode18_2 : ShapeUnsat 11 elevenFourShape18 elevenFourFix18_2 := .leaf elevenFourCombo18_2 (lpPass_from_binaryGeneric elevenFourShape18 (shapeKnown 11 elevenFourShape18) elevenFourFix18_2 elevenFourCombo18_2 elevenFourMask18
    elevenFourMask18_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode18_2

end UnionClosedBoundary.FiniteMask
