import CardinalityElevenOneTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode26_4 : ShapeUnsat 11 elevenOneShape26 elevenOneFix26_4 := .leaf elevenOneCombo26_4 (by decide +kernel)
#print axioms elevenOneNode26_4

end UnionClosedBoundary.FiniteMask
