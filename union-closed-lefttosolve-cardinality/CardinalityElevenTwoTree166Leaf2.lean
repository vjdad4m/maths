import CardinalityElevenTwoTree166Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode166_2 : ShapeUnsat 11 elevenTwoShape166 elevenTwoFix166_2 := .leaf elevenTwoCombo166_2 (lpPass_from_binaryGeneric elevenTwoShape166 (shapeKnown 11 elevenTwoShape166) elevenTwoFix166_2 elevenTwoCombo166_2 elevenTwoMask166
    elevenTwoMask166_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode166_2

end UnionClosedBoundary.FiniteMask
