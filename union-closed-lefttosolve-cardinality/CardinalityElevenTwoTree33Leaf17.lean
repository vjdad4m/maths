import CardinalityElevenTwoTree33Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode33_17 : ShapeUnsat 11 elevenTwoShape33 elevenTwoFix33_17 := .leaf elevenTwoCombo33_17 (lpPass_from_binaryGeneric elevenTwoShape33 (shapeKnown 11 elevenTwoShape33) elevenTwoFix33_17 elevenTwoCombo33_17 elevenTwoMask33
    elevenTwoMask33_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode33_17

end UnionClosedBoundary.FiniteMask
