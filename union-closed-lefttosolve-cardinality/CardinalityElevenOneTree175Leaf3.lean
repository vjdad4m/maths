import CardinalityElevenOneTree175Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode175_3 : ShapeUnsat 11 elevenOneShape175 elevenOneFix175_3 := .leaf elevenOneCombo175_3 (lpPass_from_binaryGeneric elevenOneShape175 (shapeKnown 11 elevenOneShape175) elevenOneFix175_3 elevenOneCombo175_3 elevenOneMask175
    elevenOneMask175_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode175_3

end UnionClosedBoundary.FiniteMask
