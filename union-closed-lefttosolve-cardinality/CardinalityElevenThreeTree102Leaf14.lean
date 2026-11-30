import CardinalityElevenThreeTree102Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode102_14 : ShapeUnsat 11 elevenThreeShape102 elevenThreeFix102_14 := .leaf elevenThreeCombo102_14 (lpPass_from_binaryGeneric elevenThreeShape102 (shapeKnown 11 elevenThreeShape102) elevenThreeFix102_14 elevenThreeCombo102_14 elevenThreeMask102
    elevenThreeMask102_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode102_14

end UnionClosedBoundary.FiniteMask
