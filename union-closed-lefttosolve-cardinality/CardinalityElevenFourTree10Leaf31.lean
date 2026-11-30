import CardinalityElevenFourTree10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode10_31 : ShapeUnsat 11 elevenFourShape10 elevenFourFix10_31 := .leaf elevenFourCombo10_31 (lpPass_from_binaryGeneric elevenFourShape10 (shapeKnown 11 elevenFourShape10) elevenFourFix10_31 elevenFourCombo10_31 elevenFourMask10
    elevenFourMask10_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode10_31

end UnionClosedBoundary.FiniteMask
