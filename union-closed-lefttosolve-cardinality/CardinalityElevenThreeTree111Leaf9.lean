import CardinalityElevenThreeTree111Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode111_9 : ShapeUnsat 11 elevenThreeShape111 elevenThreeFix111_9 := .leaf elevenThreeCombo111_9 (lpPass_from_binaryGeneric elevenThreeShape111 (shapeKnown 11 elevenThreeShape111) elevenThreeFix111_9 elevenThreeCombo111_9 elevenThreeMask111
    elevenThreeMask111_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode111_9

end UnionClosedBoundary.FiniteMask
