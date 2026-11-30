import CardinalityElevenFiveCubeSeedTree5Data
import CardinalityElevenFiveCubeSeedTree5Orbit1
import CardinalityElevenFiveCubeSeedTree5Orbit2
import CardinalityElevenFiveCubeSeedTree5Leaf3
import CardinalityElevenFiveCubeSeedTree5Leaf4
import CardinalityElevenFiveCubeSeedTree5Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFiveCubeSeedNode5_2 : ShapeUnsat 11 elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_2 := .orbit 107 elevenFiveCubeSeedWires5_2 elevenFiveCubeSeedOrbitOK5_2 elevenFiveCubeSeedNode5_3 elevenFiveCubeSeedNode5_4
private def elevenFiveCubeSeedNode5_1 : ShapeUnsat 11 elevenFiveCubeSeedShape5 elevenFiveCubeSeedFix5_1 := .orbit 99 elevenFiveCubeSeedWires5_1 elevenFiveCubeSeedOrbitOK5_1 elevenFiveCubeSeedNode5_2 elevenFiveCubeSeedNode5_5

def elevenFiveCubeSeedProof5 : ShapeUnsat 11 elevenFiveCubeSeedShape5 [(2032,true), (2033,false), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)] := elevenFiveCubeSeedNode5_1

end UnionClosedBoundary.FiniteMask
