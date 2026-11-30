import CardinalityElevenTwoTree161Data
import CardinalityElevenTwoTree161Orbit1
import CardinalityElevenTwoTree161Leaf2
import CardinalityElevenTwoTree161Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode161_1 : ShapeUnsat 11 elevenTwoShape161 elevenTwoFix161_1 := .orbit 776 elevenTwoWires161_1 elevenTwoOrbitOK161_1 elevenTwoNode161_2 elevenTwoNode161_3

def elevenTwoProof161 : ShapeUnsat 11 elevenTwoShape161 [] := elevenTwoNode161_1

end UnionClosedBoundary.FiniteMask
