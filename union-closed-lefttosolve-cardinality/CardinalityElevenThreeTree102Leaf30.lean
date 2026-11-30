import CardinalityElevenThreeTree102Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode102_30 : ShapeUnsat 11 elevenThreeShape102 elevenThreeFix102_30 := .leaf elevenThreeCombo102_30 (lpPass_from_binaryGeneric elevenThreeShape102 (shapeKnown 11 elevenThreeShape102) elevenThreeFix102_30 elevenThreeCombo102_30 elevenThreeMask102
    elevenThreeMask102_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode102_30

end UnionClosedBoundary.FiniteMask
