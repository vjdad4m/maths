import CardinalityElevenOneTree175Data
import CardinalityElevenOneTree175Orbit1
import CardinalityElevenOneTree175Leaf2
import CardinalityElevenOneTree175Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode175_1 : ShapeUnsat 11 elevenOneShape175 elevenOneFix175_1 := .orbit 770 elevenOneWires175_1 elevenOneOrbitOK175_1 elevenOneNode175_2 elevenOneNode175_3

def elevenOneProof175 : ShapeUnsat 11 elevenOneShape175 [] := elevenOneNode175_1

end UnionClosedBoundary.FiniteMask
