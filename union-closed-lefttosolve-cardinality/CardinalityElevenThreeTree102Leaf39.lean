import CardinalityElevenThreeTree102Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode102_39 : ShapeUnsat 11 elevenThreeShape102 elevenThreeFix102_39 := .leaf elevenThreeCombo102_39 (lpPass_from_binaryGeneric elevenThreeShape102 (shapeKnown 11 elevenThreeShape102) elevenThreeFix102_39 elevenThreeCombo102_39 elevenThreeMask102
    elevenThreeMask102_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode102_39

end UnionClosedBoundary.FiniteMask
