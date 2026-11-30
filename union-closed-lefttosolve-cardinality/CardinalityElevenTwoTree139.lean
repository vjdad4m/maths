import CardinalityElevenTwoTree139Data
import CardinalityElevenTwoTree139Orbit1
import CardinalityElevenTwoTree139Leaf2
import CardinalityElevenTwoTree139Leaf3

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenTwoNode139_1 : ShapeUnsat 11 elevenTwoShape139 elevenTwoFix139_1 := .orbit 448 elevenTwoWires139_1 elevenTwoOrbitOK139_1 elevenTwoNode139_2 elevenTwoNode139_3

def elevenTwoProof139 : ShapeUnsat 11 elevenTwoShape139 [] := elevenTwoNode139_1

end UnionClosedBoundary.FiniteMask
