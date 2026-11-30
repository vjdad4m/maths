import CardinalityElevenTwoTree116Data
import CardinalityElevenTwoTree116Orbit1
import CardinalityElevenTwoTree116Leaf2
import CardinalityElevenTwoTree116Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode116_1 : ShapeUnsat 11 elevenTwoShape116 elevenTwoFix116_1 := .orbit 13 elevenTwoWires116_1 elevenTwoOrbitOK116_1 elevenTwoNode116_2 elevenTwoNode116_3

def elevenTwoProof116 : ShapeUnsat 11 elevenTwoShape116 [] := elevenTwoNode116_1

end UnionClosedBoundary.FiniteMask
