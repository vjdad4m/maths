import CardinalityElevenThreeTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode127_14 : ShapeUnsat 11 elevenThreeShape127 elevenThreeFix127_14 := .leaf elevenThreeCombo127_14 (lpPass_from_binaryGeneric elevenThreeShape127 (shapeKnown 11 elevenThreeShape127) elevenThreeFix127_14 elevenThreeCombo127_14 elevenThreeMask127
    elevenThreeMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode127_14

end UnionClosedBoundary.FiniteMask
