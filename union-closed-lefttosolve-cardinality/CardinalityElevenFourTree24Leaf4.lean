import CardinalityElevenFourTree24Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode24_4 : ShapeUnsat 11 elevenFourShape24 elevenFourFix24_4 := .leaf elevenFourCombo24_4 (lpPass_from_binaryGeneric elevenFourShape24 (shapeKnown 11 elevenFourShape24) elevenFourFix24_4 elevenFourCombo24_4 elevenFourMask24
    elevenFourMask24_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode24_4

end UnionClosedBoundary.FiniteMask
