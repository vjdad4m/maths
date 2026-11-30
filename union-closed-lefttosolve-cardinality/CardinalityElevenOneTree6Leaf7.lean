import CardinalityElevenOneTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode6_7 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_7 := .leaf elevenOneCombo6_7 (by decide +kernel)
#print axioms elevenOneNode6_7

end UnionClosedBoundary.FiniteMask
