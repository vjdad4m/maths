import CardinalityElevenThreeTree75Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode75_37 : ShapeUnsat 11 elevenThreeShape75 elevenThreeFix75_37 := .leaf elevenThreeCombo75_37 (lpPass_from_binaryGeneric elevenThreeShape75 (shapeKnown 11 elevenThreeShape75) elevenThreeFix75_37 elevenThreeCombo75_37 elevenThreeMask75
    elevenThreeMask75_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode75_37

end UnionClosedBoundary.FiniteMask
