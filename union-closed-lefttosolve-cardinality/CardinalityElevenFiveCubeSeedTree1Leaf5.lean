import CardinalityElevenFiveCubeSeedTree1Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode1_5 : ShapeUnsat 11 elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_5 := .leaf elevenFiveCubeSeedCombo1_5 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape1 (shapeKnown 11 elevenFiveCubeSeedShape1) elevenFiveCubeSeedFix1_5 elevenFiveCubeSeedCombo1_5 elevenFiveCubeSeedMask1
    elevenFiveCubeSeedMask1_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode1_5

end UnionClosedBoundary.FiniteMask
