import CardinalityElevenOneTree175Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode175_2 : ShapeUnsat 11 elevenOneShape175 elevenOneFix175_2 := .leaf elevenOneCombo175_2 (lpPass_from_binaryGeneric elevenOneShape175 (shapeKnown 11 elevenOneShape175) elevenOneFix175_2 elevenOneCombo175_2 elevenOneMask175
    elevenOneMask175_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode175_2

end UnionClosedBoundary.FiniteMask
