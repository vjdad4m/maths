import CardinalityElevenFourTree69Data
import CardinalityElevenFourTree69Orbit1
import CardinalityElevenFourTree69Leaf2
import CardinalityElevenFourTree69Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFourNode69_1 : ShapeUnsat 11 elevenFourShape69 elevenFourFix69_1 := .orbit 1600 elevenFourWires69_1 elevenFourOrbitOK69_1 elevenFourNode69_2 elevenFourNode69_3

def elevenFourProof69 : ShapeUnsat 11 elevenFourShape69 [] := elevenFourNode69_1

end UnionClosedBoundary.FiniteMask
