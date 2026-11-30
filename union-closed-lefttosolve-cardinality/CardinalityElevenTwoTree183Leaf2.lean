import CardinalityElevenTwoTree183Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode183_2 : ShapeUnsat 11 elevenTwoShape183 elevenTwoFix183_2 := .leaf elevenTwoCombo183_2 (lpPass_from_binaryGeneric elevenTwoShape183 (shapeKnown 11 elevenTwoShape183) elevenTwoFix183_2 elevenTwoCombo183_2 elevenTwoMask183
    elevenTwoMask183_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode183_2

end UnionClosedBoundary.FiniteMask
