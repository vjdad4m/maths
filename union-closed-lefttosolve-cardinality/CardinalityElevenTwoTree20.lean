import CardinalityElevenTwoTree20Data
import CardinalityElevenTwoTree20Orbit1
import CardinalityElevenTwoTree20Leaf2
import CardinalityElevenTwoTree20Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode20_1 : ShapeUnsat 11 elevenTwoShape20 elevenTwoFix20_1 := .orbit 385 elevenTwoWires20_1 elevenTwoOrbitOK20_1 elevenTwoNode20_2 elevenTwoNode20_3

def elevenTwoProof20 : ShapeUnsat 11 elevenTwoShape20 [] := elevenTwoNode20_1

end UnionClosedBoundary.FiniteMask
