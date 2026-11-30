import CardinalityElevenFiveCubeSeedTree0Data
import CardinalityElevenFiveCubeSeedTree0Orbit1
import CardinalityElevenFiveCubeSeedTree0Orbit2
import CardinalityElevenFiveCubeSeedTree0Orbit3
import CardinalityElevenFiveCubeSeedTree0Leaf4
import CardinalityElevenFiveCubeSeedTree0Leaf5
import CardinalityElevenFiveCubeSeedTree0Leaf6
import CardinalityElevenFiveCubeSeedTree0Leaf7

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFiveCubeSeedNode0_3 : ShapeUnsat 11 elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_3 := .orbit 109 elevenFiveCubeSeedWires0_3 elevenFiveCubeSeedOrbitOK0_3 elevenFiveCubeSeedNode0_4 elevenFiveCubeSeedNode0_5
private def elevenFiveCubeSeedNode0_2 : ShapeUnsat 11 elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_2 := .orbit 225 elevenFiveCubeSeedWires0_2 elevenFiveCubeSeedOrbitOK0_2 elevenFiveCubeSeedNode0_3 elevenFiveCubeSeedNode0_6
private def elevenFiveCubeSeedNode0_1 : ShapeUnsat 11 elevenFiveCubeSeedShape0 elevenFiveCubeSeedFix0_1 := .orbit 97 elevenFiveCubeSeedWires0_1 elevenFiveCubeSeedOrbitOK0_1 elevenFiveCubeSeedNode0_2 elevenFiveCubeSeedNode0_7

def elevenFiveCubeSeedProof0 : ShapeUnsat 11 elevenFiveCubeSeedShape0 [(2032,true), (2033,true), (2034,true), (2035,true), (2036,false), (2037,false), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)] := elevenFiveCubeSeedNode0_1

end UnionClosedBoundary.FiniteMask
