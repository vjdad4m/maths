import CardinalityElevenOneTree191Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode191_5 : ShapeUnsat 11 elevenOneShape191 elevenOneFix191_5 := .leaf elevenOneCombo191_5 (lpPass_from_binaryGeneric elevenOneShape191 (shapeKnown 11 elevenOneShape191) elevenOneFix191_5 elevenOneCombo191_5 elevenOneMask191
    elevenOneMask191_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenOneNode191_5

end UnionClosedBoundary.FiniteMask
