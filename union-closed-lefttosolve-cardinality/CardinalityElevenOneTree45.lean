import CardinalityElevenOneTree45Data
import CardinalityElevenOneTree45Orbit1
import CardinalityElevenOneTree45Leaf2
import CardinalityElevenOneTree45Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode45_1 : ShapeUnsat 11 elevenOneShape45 elevenOneFix45_1 := .orbit 392 elevenOneWires45_1 elevenOneOrbitOK45_1 elevenOneNode45_2 elevenOneNode45_3

def elevenOneProof45 : ShapeUnsat 11 elevenOneShape45 [] := elevenOneNode45_1

end UnionClosedBoundary.FiniteMask
