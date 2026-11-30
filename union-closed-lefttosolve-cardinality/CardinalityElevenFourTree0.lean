import CardinalityElevenFourTree0Data
import CardinalityElevenFourTree0Orbit1
import CardinalityElevenFourTree0Leaf2
import CardinalityElevenFourTree0Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFourNode0_1 : ShapeUnsat 11 elevenFourShape0 elevenFourFix0_1 := .orbit 1027 elevenFourWires0_1 elevenFourOrbitOK0_1 elevenFourNode0_2 elevenFourNode0_3

def elevenFourProof0 : ShapeUnsat 11 elevenFourShape0 [] := elevenFourNode0_1

end UnionClosedBoundary.FiniteMask
