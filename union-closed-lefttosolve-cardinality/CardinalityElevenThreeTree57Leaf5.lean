import CardinalityElevenThreeTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode57_5 : ShapeUnsat 11 elevenThreeShape57 elevenThreeFix57_5 := .leaf elevenThreeCombo57_5 (lpPass_from_binaryGeneric elevenThreeShape57 (shapeKnown 11 elevenThreeShape57) elevenThreeFix57_5 elevenThreeCombo57_5 elevenThreeMask57
    elevenThreeMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode57_5

end UnionClosedBoundary.FiniteMask
