import CardinalityElevenThreeTree75Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode75_21 : ShapeUnsat 11 elevenThreeShape75 elevenThreeFix75_21 := .leaf elevenThreeCombo75_21 (lpPass_from_binaryGeneric elevenThreeShape75 (shapeKnown 11 elevenThreeShape75) elevenThreeFix75_21 elevenThreeCombo75_21 elevenThreeMask75
    elevenThreeMask75_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode75_21

end UnionClosedBoundary.FiniteMask
