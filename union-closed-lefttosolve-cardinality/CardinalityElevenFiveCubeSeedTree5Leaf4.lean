import CardinalityElevenFiveCubeSeedTree5Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode5_4 : ShapeUnsat 11 elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_4 := .leaf elevenFiveCubeSeedCombo5_4 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape5 (shapeKnown 11 elevenFiveCubeSeedShape5) elevenFiveCubeSeedFix5_4 elevenFiveCubeSeedCombo5_4 elevenFiveCubeSeedMask5
    elevenFiveCubeSeedMask5_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode5_4

end UnionClosedBoundary.FiniteMask
