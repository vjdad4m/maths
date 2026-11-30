import CardinalityElevenOneTree57Data
import CardinalityElevenOneTree57Orbit1
import CardinalityElevenOneTree57Orbit2
import CardinalityElevenOneTree57Leaf3
import CardinalityElevenOneTree57Leaf4
import CardinalityElevenOneTree57Leaf5

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

private def elevenOneNode57_2 : ShapeUnsat 11 elevenOneShape57 elevenOneFix57_2 := .orbit 25 elevenOneWires57_2 elevenOneOrbitOK57_2 elevenOneNode57_3 elevenOneNode57_4
private def elevenOneNode57_1 : ShapeUnsat 11 elevenOneShape57 elevenOneFix57_1 := .orbit 56 elevenOneWires57_1 elevenOneOrbitOK57_1 elevenOneNode57_2 elevenOneNode57_5

def elevenOneProof57 : ShapeUnsat 11 elevenOneShape57 [] := elevenOneNode57_1

end UnionClosedBoundary.FiniteMask
