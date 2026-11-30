import CardinalityElevenOneTree146Data
import CardinalityElevenOneTree146Orbit1
import CardinalityElevenOneTree146Leaf2
import CardinalityElevenOneTree146Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode146_1 : ShapeUnsat 11 elevenOneShape146 elevenOneFix146_1 := .orbit 386 elevenOneWires146_1 elevenOneOrbitOK146_1 elevenOneNode146_2 elevenOneNode146_3

def elevenOneProof146 : ShapeUnsat 11 elevenOneShape146 [] := elevenOneNode146_1

end UnionClosedBoundary.FiniteMask
