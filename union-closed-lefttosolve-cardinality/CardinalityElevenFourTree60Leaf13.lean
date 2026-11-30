import CardinalityElevenFourTree60Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode60_13 : ShapeUnsat 11 elevenFourShape60 elevenFourFix60_13 := .leaf elevenFourCombo60_13 (lpPass_from_binaryGeneric elevenFourShape60 (shapeKnown 11 elevenFourShape60) elevenFourFix60_13 elevenFourCombo60_13 elevenFourMask60
    elevenFourMask60_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode60_13

end UnionClosedBoundary.FiniteMask
