import CardinalityElevenTwoTree43Data
import CardinalityElevenTwoTree43Orbit1
import CardinalityElevenTwoTree43Orbit2
import CardinalityElevenTwoTree43Leaf3
import CardinalityElevenTwoTree43Leaf4
import CardinalityElevenTwoTree43Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode43_2 : ShapeUnsat 11 elevenTwoShape43 elevenTwoFix43_2 := .orbit 225 elevenTwoWires43_2 elevenTwoOrbitOK43_2 elevenTwoNode43_3 elevenTwoNode43_4
private def elevenTwoNode43_1 : ShapeUnsat 11 elevenTwoShape43 elevenTwoFix43_1 := .orbit 97 elevenTwoWires43_1 elevenTwoOrbitOK43_1 elevenTwoNode43_2 elevenTwoNode43_5

def elevenTwoProof43 : ShapeUnsat 11 elevenTwoShape43 [] := elevenTwoNode43_1

end UnionClosedBoundary.FiniteMask
