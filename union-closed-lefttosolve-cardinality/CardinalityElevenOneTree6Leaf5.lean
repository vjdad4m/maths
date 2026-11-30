import CardinalityElevenOneTree6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode6_5 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_5 := .leaf elevenOneCombo6_5 (by decide +kernel)
#print axioms elevenOneNode6_5

end UnionClosedBoundary.FiniteMask
