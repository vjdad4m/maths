import CardinalityElevenOneTree26Data
import CardinalityElevenOneTree26Orbit1
import CardinalityElevenOneTree26Orbit2
import CardinalityElevenOneTree26Leaf3
import CardinalityElevenOneTree26Leaf4
import CardinalityElevenOneTree26Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode26_2 : ShapeUnsat 11 elevenOneShape26 elevenOneFix26_2 := .orbit 193 elevenOneWires26_2 elevenOneOrbitOK26_2 elevenOneNode26_3 elevenOneNode26_4
private def elevenOneNode26_1 : ShapeUnsat 11 elevenOneShape26 elevenOneFix26_1 := .orbit 448 elevenOneWires26_1 elevenOneOrbitOK26_1 elevenOneNode26_2 elevenOneNode26_5

def elevenOneProof26 : ShapeUnsat 11 elevenOneShape26 [] := elevenOneNode26_1

end UnionClosedBoundary.FiniteMask
