import CardinalityElevenTwoTree10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode10_7 : ShapeUnsat 11 elevenTwoShape10 elevenTwoFix10_7 := .leaf elevenTwoCombo10_7 (lpPass_from_binaryGeneric elevenTwoShape10 (shapeKnown 11 elevenTwoShape10) elevenTwoFix10_7 elevenTwoCombo10_7 elevenTwoMask10
    elevenTwoMask10_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode10_7

end UnionClosedBoundary.FiniteMask
