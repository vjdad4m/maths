import CardinalityElevenTwoTree166Data
import CardinalityElevenTwoTree166Orbit1
import CardinalityElevenTwoTree166Leaf2
import CardinalityElevenTwoTree166Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode166_1 : ShapeUnsat 11 elevenTwoShape166 elevenTwoFix166_1 := .orbit 536 elevenTwoWires166_1 elevenTwoOrbitOK166_1 elevenTwoNode166_2 elevenTwoNode166_3

def elevenTwoProof166 : ShapeUnsat 11 elevenTwoShape166 [] := elevenTwoNode166_1

end UnionClosedBoundary.FiniteMask
