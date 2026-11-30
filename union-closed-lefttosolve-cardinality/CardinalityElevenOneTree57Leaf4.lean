import CardinalityElevenOneTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode57_4 : ShapeUnsat 11 elevenOneShape57 elevenOneFix57_4 := .leaf elevenOneCombo57_4 (by decide +kernel)
#print axioms elevenOneNode57_4

end UnionClosedBoundary.FiniteMask
