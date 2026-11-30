import CardinalityElevenThreeTree75Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode75_53 : ShapeUnsat 11 elevenThreeShape75 elevenThreeFix75_53 := .leaf elevenThreeCombo75_53 (lpPass_from_binaryGeneric elevenThreeShape75 (shapeKnown 11 elevenThreeShape75) elevenThreeFix75_53 elevenThreeCombo75_53 elevenThreeMask75
    elevenThreeMask75_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode75_53

end UnionClosedBoundary.FiniteMask
