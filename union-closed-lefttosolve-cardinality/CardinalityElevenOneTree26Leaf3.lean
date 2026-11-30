import CardinalityElevenOneTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode26_3 : ShapeUnsat 11 elevenOneShape26 elevenOneFix26_3 := .leaf elevenOneCombo26_3 (by decide +kernel)
#print axioms elevenOneNode26_3

end UnionClosedBoundary.FiniteMask
