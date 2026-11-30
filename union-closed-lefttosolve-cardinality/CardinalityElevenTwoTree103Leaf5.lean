import CardinalityElevenTwoTree103Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode103_5 : ShapeUnsat 11 elevenTwoShape103 elevenTwoFix103_5 := .leaf elevenTwoCombo103_5 (lpPass_from_binaryGeneric elevenTwoShape103 (shapeKnown 11 elevenTwoShape103) elevenTwoFix103_5 elevenTwoCombo103_5 elevenTwoMask103
    elevenTwoMask103_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode103_5

end UnionClosedBoundary.FiniteMask
