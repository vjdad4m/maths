import CardinalityElevenThreeTree75Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode75_36 : ShapeUnsat 11 elevenThreeShape75 elevenThreeFix75_36 := .leaf elevenThreeCombo75_36 (lpPass_from_binaryGeneric elevenThreeShape75 (shapeKnown 11 elevenThreeShape75) elevenThreeFix75_36 elevenThreeCombo75_36 elevenThreeMask75
    elevenThreeMask75_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode75_36

end UnionClosedBoundary.FiniteMask
