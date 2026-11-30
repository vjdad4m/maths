import CardinalityElevenOneTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneNode57_3 : ShapeUnsat 11 elevenOneShape57 elevenOneFix57_3 := .leaf elevenOneCombo57_3 (by decide +kernel)
#print axioms elevenOneNode57_3

end UnionClosedBoundary.FiniteMask
