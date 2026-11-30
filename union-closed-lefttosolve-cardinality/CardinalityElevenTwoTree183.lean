import CardinalityElevenTwoTree183Data
import CardinalityElevenTwoTree183Orbit1
import CardinalityElevenTwoTree183Leaf2
import CardinalityElevenTwoTree183Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode183_1 : ShapeUnsat 11 elevenTwoShape183 elevenTwoFix183_1 := .orbit 50 elevenTwoWires183_1 elevenTwoOrbitOK183_1 elevenTwoNode183_2 elevenTwoNode183_3

def elevenTwoProof183 : ShapeUnsat 11 elevenTwoShape183 [] := elevenTwoNode183_1

end UnionClosedBoundary.FiniteMask
