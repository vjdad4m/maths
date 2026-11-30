import CardinalityElevenFiveCubeSeedTree7Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode7_5 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_5 := .leaf elevenFiveCubeSeedCombo7_5 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape7 (shapeKnown 11 elevenFiveCubeSeedShape7) elevenFiveCubeSeedFix7_5 elevenFiveCubeSeedCombo7_5 elevenFiveCubeSeedMask7
    elevenFiveCubeSeedMask7_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode7_5

end UnionClosedBoundary.FiniteMask
