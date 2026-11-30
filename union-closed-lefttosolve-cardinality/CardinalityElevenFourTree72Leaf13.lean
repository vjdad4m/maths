import CardinalityElevenFourTree72Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode72_13 : ShapeUnsat 11 elevenFourShape72 elevenFourFix72_13 := .leaf elevenFourCombo72_13 (lpPass_from_binaryGeneric elevenFourShape72 (shapeKnown 11 elevenFourShape72) elevenFourFix72_13 elevenFourCombo72_13 elevenFourMask72
    elevenFourMask72_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode72_13

end UnionClosedBoundary.FiniteMask
