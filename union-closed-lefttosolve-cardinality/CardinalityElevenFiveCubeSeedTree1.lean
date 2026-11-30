import CardinalityElevenFiveCubeSeedTree1Data
import CardinalityElevenFiveCubeSeedTree1Orbit1
import CardinalityElevenFiveCubeSeedTree1Orbit2
import CardinalityElevenFiveCubeSeedTree1Orbit3
import CardinalityElevenFiveCubeSeedTree1Leaf4
import CardinalityElevenFiveCubeSeedTree1Leaf5
import CardinalityElevenFiveCubeSeedTree1Leaf6
import CardinalityElevenFiveCubeSeedTree1Leaf7

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFiveCubeSeedNode1_3 : ShapeUnsat 11 elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_3 := .orbit 224 elevenFiveCubeSeedWires1_3 elevenFiveCubeSeedOrbitOK1_3 elevenFiveCubeSeedNode1_4 elevenFiveCubeSeedNode1_5
private def elevenFiveCubeSeedNode1_2 : ShapeUnsat 11 elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_2 := .orbit 107 elevenFiveCubeSeedWires1_2 elevenFiveCubeSeedOrbitOK1_2 elevenFiveCubeSeedNode1_3 elevenFiveCubeSeedNode1_6
private def elevenFiveCubeSeedNode1_1 : ShapeUnsat 11 elevenFiveCubeSeedShape1 elevenFiveCubeSeedFix1_1 := .orbit 99 elevenFiveCubeSeedWires1_1 elevenFiveCubeSeedOrbitOK1_1 elevenFiveCubeSeedNode1_2 elevenFiveCubeSeedNode1_7

def elevenFiveCubeSeedProof1 : ShapeUnsat 11 elevenFiveCubeSeedShape1 [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)] := elevenFiveCubeSeedNode1_1

end UnionClosedBoundary.FiniteMask
