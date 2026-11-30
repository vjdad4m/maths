import CardinalityElevenOneTree131Data
import CardinalityElevenOneTree131Orbit1
import CardinalityElevenOneTree131Leaf2
import CardinalityElevenOneTree131Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode131_1 : ShapeUnsat 11 elevenOneShape131 elevenOneFix131_1 := .orbit 224 elevenOneWires131_1 elevenOneOrbitOK131_1 elevenOneNode131_2 elevenOneNode131_3

def elevenOneProof131 : ShapeUnsat 11 elevenOneShape131 [] := elevenOneNode131_1

end UnionClosedBoundary.FiniteMask
