import CardinalityElevenThreeTree43Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode43_6 : ShapeUnsat 11 elevenThreeShape43 elevenThreeFix43_6 := .leaf elevenThreeCombo43_6 (lpPass_from_binaryGeneric elevenThreeShape43 (shapeKnown 11 elevenThreeShape43) elevenThreeFix43_6 elevenThreeCombo43_6 elevenThreeMask43
    elevenThreeMask43_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode43_6

end UnionClosedBoundary.FiniteMask
