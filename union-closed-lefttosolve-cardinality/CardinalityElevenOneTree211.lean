import CardinalityElevenOneTree211Data
import CardinalityElevenOneTree211Orbit1
import CardinalityElevenOneTree211Leaf2
import CardinalityElevenOneTree211Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode211_1 : ShapeUnsat 11 elevenOneShape211 elevenOneFix211_1 := .orbit 14 elevenOneWires211_1 elevenOneOrbitOK211_1 elevenOneNode211_2 elevenOneNode211_3

def elevenOneProof211 : ShapeUnsat 11 elevenOneShape211 [] := elevenOneNode211_1

end UnionClosedBoundary.FiniteMask
