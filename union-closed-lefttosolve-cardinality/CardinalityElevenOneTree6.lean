import CardinalityElevenOneTree6Data
import CardinalityElevenOneTree6Orbit1
import CardinalityElevenOneTree6Orbit2
import CardinalityElevenOneTree6Orbit3
import CardinalityElevenOneTree6Orbit4
import CardinalityElevenOneTree6Leaf5
import CardinalityElevenOneTree6Leaf6
import CardinalityElevenOneTree6Leaf7
import CardinalityElevenOneTree6Leaf8
import CardinalityElevenOneTree6Leaf9

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode6_4 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_4 := .orbit 896 elevenOneWires6_4 elevenOneOrbitOK6_4 elevenOneNode6_5 elevenOneNode6_6
private def elevenOneNode6_3 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_3 := .orbit 408 elevenOneWires6_3 elevenOneOrbitOK6_3 elevenOneNode6_4 elevenOneNode6_7
private def elevenOneNode6_2 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_2 := .orbit 390 elevenOneWires6_2 elevenOneOrbitOK6_2 elevenOneNode6_3 elevenOneNode6_8
private def elevenOneNode6_1 : ShapeUnsat 11 elevenOneShape6 elevenOneFix6_1 := .orbit 385 elevenOneWires6_1 elevenOneOrbitOK6_1 elevenOneNode6_2 elevenOneNode6_9

def elevenOneProof6 : ShapeUnsat 11 elevenOneShape6 [] := elevenOneNode6_1

end UnionClosedBoundary.FiniteMask
