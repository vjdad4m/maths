import CardinalityElevenFiveCubeSeedTree4Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode4_5 : ShapeUnsat 11 elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_5 := .leaf elevenFiveCubeSeedCombo4_5 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape4 (shapeKnown 11 elevenFiveCubeSeedShape4) elevenFiveCubeSeedFix4_5 elevenFiveCubeSeedCombo4_5 elevenFiveCubeSeedMask4
    elevenFiveCubeSeedMask4_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode4_5

end UnionClosedBoundary.FiniteMask
