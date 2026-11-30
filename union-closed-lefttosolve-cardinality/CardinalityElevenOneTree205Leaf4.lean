import CardinalityElevenOneTree205Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode205_4 : ShapeUnsat 11 elevenOneShape205 elevenOneFix205_4 := .leaf elevenOneCombo205_4 (lpPass_from_binaryGeneric elevenOneShape205 (shapeKnown 11 elevenOneShape205) elevenOneFix205_4 elevenOneCombo205_4 elevenOneMask205
    elevenOneMask205_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode205_4

end UnionClosedBoundary.FiniteMask
