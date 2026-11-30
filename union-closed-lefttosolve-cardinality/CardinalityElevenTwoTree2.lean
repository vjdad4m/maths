import CardinalityElevenTwoTree2Data
import CardinalityElevenTwoTree2Orbit1
import CardinalityElevenTwoTree2Leaf2
import CardinalityElevenTwoTree2Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode2_1 : ShapeUnsat 11 elevenTwoShape2 elevenTwoFix2_1 := .orbit 769 elevenTwoWires2_1 elevenTwoOrbitOK2_1 elevenTwoNode2_2 elevenTwoNode2_3

def elevenTwoProof2 : ShapeUnsat 11 elevenTwoShape2 [] := elevenTwoNode2_1

end UnionClosedBoundary.FiniteMask
