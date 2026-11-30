import CardinalityElevenThreeTree43Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode43_4 : ShapeUnsat 11 elevenThreeShape43 elevenThreeFix43_4 := .leaf elevenThreeCombo43_4 (lpPass_from_binaryGeneric elevenThreeShape43 (shapeKnown 11 elevenThreeShape43) elevenThreeFix43_4 elevenThreeCombo43_4 elevenThreeMask43
    elevenThreeMask43_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode43_4

end UnionClosedBoundary.FiniteMask
