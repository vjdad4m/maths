import CardinalityElevenTwoTree33Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode33_16 : ShapeUnsat 11 elevenTwoShape33 elevenTwoFix33_16 := .leaf elevenTwoCombo33_16 (lpPass_from_binaryGeneric elevenTwoShape33 (shapeKnown 11 elevenTwoShape33) elevenTwoFix33_16 elevenTwoCombo33_16 elevenTwoMask33
    elevenTwoMask33_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode33_16

end UnionClosedBoundary.FiniteMask
