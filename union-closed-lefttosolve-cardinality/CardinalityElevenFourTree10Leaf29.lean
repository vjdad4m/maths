import CardinalityElevenFourTree10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode10_29 : ShapeUnsat 11 elevenFourShape10 elevenFourFix10_29 := .leaf elevenFourCombo10_29 (lpPass_from_binaryGeneric elevenFourShape10 (shapeKnown 11 elevenFourShape10) elevenFourFix10_29 elevenFourCombo10_29 elevenFourMask10
    elevenFourMask10_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode10_29

end UnionClosedBoundary.FiniteMask
