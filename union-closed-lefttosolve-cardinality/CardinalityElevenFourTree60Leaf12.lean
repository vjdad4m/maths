import CardinalityElevenFourTree60Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode60_12 : ShapeUnsat 11 elevenFourShape60 elevenFourFix60_12 := .leaf elevenFourCombo60_12 (lpPass_from_binaryGeneric elevenFourShape60 (shapeKnown 11 elevenFourShape60) elevenFourFix60_12 elevenFourCombo60_12 elevenFourMask60
    elevenFourMask60_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode60_12

end UnionClosedBoundary.FiniteMask
