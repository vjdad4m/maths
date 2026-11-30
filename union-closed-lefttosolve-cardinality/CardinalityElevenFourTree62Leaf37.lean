import CardinalityElevenFourTree62Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode62_37 : ShapeUnsat 11 elevenFourShape62 elevenFourFix62_37 := .leaf elevenFourCombo62_37 (lpPass_from_binaryGeneric elevenFourShape62 (shapeKnown 11 elevenFourShape62) elevenFourFix62_37 elevenFourCombo62_37 elevenFourMask62
    elevenFourMask62_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode62_37

end UnionClosedBoundary.FiniteMask
