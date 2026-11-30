import CardinalityElevenFourTree10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode10_16 : ShapeUnsat 11 elevenFourShape10 elevenFourFix10_16 := .leaf elevenFourCombo10_16 (lpPass_from_binaryGeneric elevenFourShape10 (shapeKnown 11 elevenFourShape10) elevenFourFix10_16 elevenFourCombo10_16 elevenFourMask10
    elevenFourMask10_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode10_16

end UnionClosedBoundary.FiniteMask
