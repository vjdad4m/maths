import CardinalityElevenThreeTree111Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode111_10 : ShapeUnsat 11 elevenThreeShape111 elevenThreeFix111_10 := .leaf elevenThreeCombo111_10 (lpPass_from_binaryGeneric elevenThreeShape111 (shapeKnown 11 elevenThreeShape111) elevenThreeFix111_10 elevenThreeCombo111_10 elevenThreeMask111
    elevenThreeMask111_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode111_10

end UnionClosedBoundary.FiniteMask
