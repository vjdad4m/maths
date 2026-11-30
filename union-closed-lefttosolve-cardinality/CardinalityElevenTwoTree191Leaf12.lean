import CardinalityElevenTwoTree191Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoNode191_12 : ShapeUnsat 11 elevenTwoShape191 elevenTwoFix191_12 := .leaf elevenTwoCombo191_12 (lpPass_from_binaryGeneric elevenTwoShape191 (shapeKnown 11 elevenTwoShape191) elevenTwoFix191_12 elevenTwoCombo191_12 elevenTwoMask191
    elevenTwoMask191_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenTwoNode191_12

end UnionClosedBoundary.FiniteMask
