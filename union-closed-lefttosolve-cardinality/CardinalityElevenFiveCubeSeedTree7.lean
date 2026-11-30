import CardinalityElevenFiveCubeSeedTree7Data
import CardinalityElevenFiveCubeSeedTree7Orbit1
import CardinalityElevenFiveCubeSeedTree7Orbit2
import CardinalityElevenFiveCubeSeedTree7Orbit3
import CardinalityElevenFiveCubeSeedTree7Orbit4
import CardinalityElevenFiveCubeSeedTree7Leaf5
import CardinalityElevenFiveCubeSeedTree7Leaf6
import CardinalityElevenFiveCubeSeedTree7Leaf7
import CardinalityElevenFiveCubeSeedTree7Leaf8
import CardinalityElevenFiveCubeSeedTree7Leaf9

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenFiveCubeSeedNode7_4 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_4 := .orbit 225 elevenFiveCubeSeedWires7_4 elevenFiveCubeSeedOrbitOK7_4 elevenFiveCubeSeedNode7_5 elevenFiveCubeSeedNode7_6
private def elevenFiveCubeSeedNode7_3 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_3 := .orbit 224 elevenFiveCubeSeedWires7_3 elevenFiveCubeSeedOrbitOK7_3 elevenFiveCubeSeedNode7_4 elevenFiveCubeSeedNode7_7
private def elevenFiveCubeSeedNode7_2 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_2 := .orbit 107 elevenFiveCubeSeedWires7_2 elevenFiveCubeSeedOrbitOK7_2 elevenFiveCubeSeedNode7_3 elevenFiveCubeSeedNode7_8
private def elevenFiveCubeSeedNode7_1 : ShapeUnsat 11 elevenFiveCubeSeedShape7 elevenFiveCubeSeedFix7_1 := .orbit 99 elevenFiveCubeSeedWires7_1 elevenFiveCubeSeedOrbitOK7_1 elevenFiveCubeSeedNode7_2 elevenFiveCubeSeedNode7_9

def elevenFiveCubeSeedProof7 : ShapeUnsat 11 elevenFiveCubeSeedShape7 [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)] := elevenFiveCubeSeedNode7_1

end UnionClosedBoundary.FiniteMask
