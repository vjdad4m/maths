import CardinalityElevenOneTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode6_8 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_8 := .leaf elevenOneCombo6_8 (by decide +kernel)
#print axioms elevenOneNode6_8

end UnionClosedBoundary.FiniteMask
