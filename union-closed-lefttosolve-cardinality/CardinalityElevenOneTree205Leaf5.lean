import CardinalityElevenOneTree205Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode205_5 : ShapeUnsat 11 elevenOneShape205 elevenOneFix205_5 := .leaf elevenOneCombo205_5 (lpPass_from_binaryGeneric elevenOneShape205 (shapeKnown 11 elevenOneShape205) elevenOneFix205_5 elevenOneCombo205_5 elevenOneMask205
    elevenOneMask205_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode205_5

end UnionClosedBoundary.FiniteMask
