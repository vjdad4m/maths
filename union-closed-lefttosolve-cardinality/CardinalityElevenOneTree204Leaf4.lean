import CardinalityElevenOneTree204Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode204_4 : ShapeUnsat 11 elevenOneShape204 elevenOneFix204_4 := .leaf elevenOneCombo204_4 (by decide +kernel)
#print axioms elevenOneNode204_4

end UnionClosedBoundary.FiniteMask
