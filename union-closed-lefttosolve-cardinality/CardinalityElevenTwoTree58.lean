import CardinalityElevenTwoTree58Data
import CardinalityElevenTwoTree58Orbit1
import CardinalityElevenTwoTree58Orbit2
import CardinalityElevenTwoTree58Leaf3
import CardinalityElevenTwoTree58Leaf4
import CardinalityElevenTwoTree58Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode58_2 : ShapeUnsat 11 elevenTwoShape58 elevenTwoFix58_2 := .orbit 385 elevenTwoWires58_2 elevenTwoOrbitOK58_2 elevenTwoNode58_3 elevenTwoNode58_4
private def elevenTwoNode58_1 : ShapeUnsat 11 elevenTwoShape58 elevenTwoFix58_1 := .orbit 388 elevenTwoWires58_1 elevenTwoOrbitOK58_1 elevenTwoNode58_2 elevenTwoNode58_5

def elevenTwoProof58 : ShapeUnsat 11 elevenTwoShape58 [] := elevenTwoNode58_1

end UnionClosedBoundary.FiniteMask
