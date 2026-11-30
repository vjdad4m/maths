import CardinalityElevenFiveCubeSeedTree3Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode3_11 : ShapeUnsat 11 elevenFiveCubeSeedShape3 elevenFiveCubeSeedFix3_11 := .leaf elevenFiveCubeSeedCombo3_11 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape3 (shapeKnown 11 elevenFiveCubeSeedShape3) elevenFiveCubeSeedFix3_11 elevenFiveCubeSeedCombo3_11 elevenFiveCubeSeedMask3
    elevenFiveCubeSeedMask3_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode3_11

end UnionClosedBoundary.FiniteMask
