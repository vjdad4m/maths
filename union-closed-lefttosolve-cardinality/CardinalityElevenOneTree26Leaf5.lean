import CardinalityElevenOneTree26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode26_5 : ShapeUnsat 11 elevenOneShape26 elevenOneFix26_5 := .leaf elevenOneCombo26_5 (by decide +kernel)
#print axioms elevenOneNode26_5

end UnionClosedBoundary.FiniteMask
