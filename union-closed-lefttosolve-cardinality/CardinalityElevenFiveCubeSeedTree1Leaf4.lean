import CardinalityElevenFiveCubeSeedTree1Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode1_4 : ShapeUnsat 11 elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_4 := .leaf elevenFiveCubeSeedCombo1_4 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape1 (shapeKnown 11 elevenFiveCubeSeedShape1) elevenFiveCubeSeedFix1_4 elevenFiveCubeSeedCombo1_4 elevenFiveCubeSeedMask1
    elevenFiveCubeSeedMask1_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode1_4

end UnionClosedBoundary.FiniteMask
