import CardinalityElevenFiveCubeSeedTree7Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode7_8 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_8 := .leaf elevenFiveCubeSeedCombo7_8 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape7 (shapeKnown 11 elevenFiveCubeSeedShape7) elevenFiveCubeSeedFix7_8 elevenFiveCubeSeedCombo7_8 elevenFiveCubeSeedMask7
    elevenFiveCubeSeedMask7_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode7_8

end UnionClosedBoundary.FiniteMask
