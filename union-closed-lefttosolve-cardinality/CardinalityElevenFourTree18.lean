import CardinalityElevenFourTree18Data
import CardinalityElevenFourTree18Orbit1
import CardinalityElevenFourTree18Leaf2
import CardinalityElevenFourTree18Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFourNode18_1 : ShapeUnsat 11 elevenFourShape18 elevenFourFix18_1 := .orbit 1537 elevenFourWires18_1 elevenFourOrbitOK18_1 elevenFourNode18_2 elevenFourNode18_3

def elevenFourProof18 : ShapeUnsat 11 elevenFourShape18 [] := elevenFourNode18_1

end UnionClosedBoundary.FiniteMask
