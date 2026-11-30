import CardinalityElevenFourTree72Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode72_8 : ShapeUnsat 11 elevenFourShape72 elevenFourFix72_8 := .leaf elevenFourCombo72_8 (lpPass_from_binaryGeneric elevenFourShape72 (shapeKnown 11 elevenFourShape72) elevenFourFix72_8 elevenFourCombo72_8 elevenFourMask72
    elevenFourMask72_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode72_8

end UnionClosedBoundary.FiniteMask
