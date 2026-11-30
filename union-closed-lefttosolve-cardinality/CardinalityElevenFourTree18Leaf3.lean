import CardinalityElevenFourTree18Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode18_3 : ShapeUnsat 11 elevenFourShape18 elevenFourFix18_3 := .leaf elevenFourCombo18_3 (lpPass_from_binaryGeneric elevenFourShape18 (shapeKnown 11 elevenFourShape18) elevenFourFix18_3 elevenFourCombo18_3 elevenFourMask18
    elevenFourMask18_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode18_3

end UnionClosedBoundary.FiniteMask
