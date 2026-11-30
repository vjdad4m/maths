import CardinalityElevenTwoTree10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode10_8 : ShapeUnsat 11 elevenTwoShape10 elevenTwoFix10_8 := .leaf elevenTwoCombo10_8 (lpPass_from_binaryGeneric elevenTwoShape10 (shapeKnown 11 elevenTwoShape10) elevenTwoFix10_8 elevenTwoCombo10_8 elevenTwoMask10
    elevenTwoMask10_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode10_8

end UnionClosedBoundary.FiniteMask
