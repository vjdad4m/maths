import CardinalityElevenFiveCubeSeedTree4Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFiveCubeSeedNode4_4 : ShapeUnsat 11 elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_4 := .leaf elevenFiveCubeSeedCombo4_4 (lpPass_from_binaryGeneric elevenFiveCubeSeedShape4 (shapeKnown 11 elevenFiveCubeSeedShape4) elevenFiveCubeSeedFix4_4 elevenFiveCubeSeedCombo4_4 elevenFiveCubeSeedMask4
    elevenFiveCubeSeedMask4_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFiveCubeSeedNode4_4

end UnionClosedBoundary.FiniteMask
