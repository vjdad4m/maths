import CardinalityElevenTwoTree170Data
import CardinalityElevenTwoTree170Orbit1
import CardinalityElevenTwoTree170Leaf2
import CardinalityElevenTwoTree170Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode170_1 : ShapeUnsat 11 elevenTwoShape170 elevenTwoFix170_1 := .orbit 56 elevenTwoWires170_1 elevenTwoOrbitOK170_1 elevenTwoNode170_2 elevenTwoNode170_3

def elevenTwoProof170 : ShapeUnsat 11 elevenTwoShape170 [] := elevenTwoNode170_1

end UnionClosedBoundary.FiniteMask
