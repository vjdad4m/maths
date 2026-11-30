import CardinalityElevenFourTree13Data
import CardinalityElevenFourTree13Orbit1
import CardinalityElevenFourTree13Leaf2
import CardinalityElevenFourTree13Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFourNode13_1 : ShapeUnsat 11 elevenFourShape13 elevenFourFix13_1 := .orbit 385 elevenFourWires13_1 elevenFourOrbitOK13_1 elevenFourNode13_2 elevenFourNode13_3

def elevenFourProof13 : ShapeUnsat 11 elevenFourShape13 [] := elevenFourNode13_1

end UnionClosedBoundary.FiniteMask
