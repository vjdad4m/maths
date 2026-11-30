import CardinalityElevenOneTree213Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode213_4 : ShapeUnsat 11 elevenOneShape213 elevenOneFix213_4 := .leaf elevenOneCombo213_4 (lpPass_from_binaryGeneric elevenOneShape213 (shapeKnown 11 elevenOneShape213) elevenOneFix213_4 elevenOneCombo213_4 elevenOneMask213
    elevenOneMask213_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode213_4

end UnionClosedBoundary.FiniteMask
