import CardinalityElevenFourTree2Data
import CardinalityElevenFourTree2Orbit1
import CardinalityElevenFourTree2Orbit2
import CardinalityElevenFourTree2Leaf3
import CardinalityElevenFourTree2Leaf4
import CardinalityElevenFourTree2Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFourNode2_2 : ShapeUnsat 11 elevenFourShape2 elevenFourFix2_2 := .orbit 771 elevenFourWires2_2 elevenFourOrbitOK2_2 elevenFourNode2_3 elevenFourNode2_4
private def elevenFourNode2_1 : ShapeUnsat 11 elevenFourShape2 elevenFourFix2_1 := .orbit 259 elevenFourWires2_1 elevenFourOrbitOK2_1 elevenFourNode2_2 elevenFourNode2_5

def elevenFourProof2 : ShapeUnsat 11 elevenFourShape2 [] := elevenFourNode2_1

end UnionClosedBoundary.FiniteMask
