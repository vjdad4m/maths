import CardinalityElevenThreeTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode127_12 : ShapeUnsat 11 elevenThreeShape127 elevenThreeFix127_12 := .leaf elevenThreeCombo127_12 (lpPass_from_binaryGeneric elevenThreeShape127 (shapeKnown 11 elevenThreeShape127) elevenThreeFix127_12 elevenThreeCombo127_12 elevenThreeMask127
    elevenThreeMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode127_12

end UnionClosedBoundary.FiniteMask
