import CardinalityElevenFourTree62Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode62_30 : ShapeUnsat 11 elevenFourShape62 elevenFourFix62_30 := .leaf elevenFourCombo62_30 (lpPass_from_binaryGeneric elevenFourShape62 (shapeKnown 11 elevenFourShape62) elevenFourFix62_30 elevenFourCombo62_30 elevenFourMask62
    elevenFourMask62_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode62_30

end UnionClosedBoundary.FiniteMask
