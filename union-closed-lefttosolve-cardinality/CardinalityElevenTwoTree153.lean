import CardinalityElevenTwoTree153Data
import CardinalityElevenTwoTree153Orbit1
import CardinalityElevenTwoTree153Leaf2
import CardinalityElevenTwoTree153Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode153_1 : ShapeUnsat 11 elevenTwoShape153 elevenTwoFix153_1 := .orbit 392 elevenTwoWires153_1 elevenTwoOrbitOK153_1 elevenTwoNode153_2 elevenTwoNode153_3

def elevenTwoProof153 : ShapeUnsat 11 elevenTwoShape153 [] := elevenTwoNode153_1

end UnionClosedBoundary.FiniteMask
