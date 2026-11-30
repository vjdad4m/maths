import CardinalityElevenFourSeedTree43Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourSeedNode43_14 : ShapeUnsat 11 elevenFourSeedShape43 elevenFourSeedFix43_14 := .leaf elevenFourSeedCombo43_14 (lpPass_from_binaryGeneric elevenFourSeedShape43 (shapeKnown 11 elevenFourSeedShape43) elevenFourSeedFix43_14 elevenFourSeedCombo43_14 elevenFourSeedMask43
    elevenFourSeedMask43_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourSeedNode43_14

end UnionClosedBoundary.FiniteMask
