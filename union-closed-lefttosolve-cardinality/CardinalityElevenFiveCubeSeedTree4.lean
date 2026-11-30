import CardinalityElevenFiveCubeSeedTree4Data
import CardinalityElevenFiveCubeSeedTree4Orbit1
import CardinalityElevenFiveCubeSeedTree4Orbit2
import CardinalityElevenFiveCubeSeedTree4Orbit3
import CardinalityElevenFiveCubeSeedTree4Leaf4
import CardinalityElevenFiveCubeSeedTree4Leaf5
import CardinalityElevenFiveCubeSeedTree4Leaf6
import CardinalityElevenFiveCubeSeedTree4Leaf7

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFiveCubeSeedNode4_3 : ShapeUnsat 11 elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_3 := .orbit 97 elevenFiveCubeSeedWires4_3 elevenFiveCubeSeedOrbitOK4_3 elevenFiveCubeSeedNode4_4 elevenFiveCubeSeedNode4_5
private def elevenFiveCubeSeedNode4_2 : ShapeUnsat 11 elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_2 := .orbit 225 elevenFiveCubeSeedWires4_2 elevenFiveCubeSeedOrbitOK4_2 elevenFiveCubeSeedNode4_3 elevenFiveCubeSeedNode4_6
private def elevenFiveCubeSeedNode4_1 : ShapeUnsat 11 elevenFiveCubeSeedShape4 elevenFiveCubeSeedFix4_1 := .orbit 224 elevenFiveCubeSeedWires4_1 elevenFiveCubeSeedOrbitOK4_1 elevenFiveCubeSeedNode4_2 elevenFiveCubeSeedNode4_7

def elevenFiveCubeSeedProof4 : ShapeUnsat 11 elevenFiveCubeSeedShape4 [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,false), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)] := elevenFiveCubeSeedNode4_1

end UnionClosedBoundary.FiniteMask
