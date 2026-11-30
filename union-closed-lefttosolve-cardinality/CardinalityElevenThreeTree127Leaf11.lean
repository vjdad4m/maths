import CardinalityElevenThreeTree127Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode127_11 : ShapeUnsat 11 elevenThreeShape127 elevenThreeFix127_11 := .leaf elevenThreeCombo127_11 (lpPass_from_binaryGeneric elevenThreeShape127 (shapeKnown 11 elevenThreeShape127) elevenThreeFix127_11 elevenThreeCombo127_11 elevenThreeMask127
    elevenThreeMask127_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode127_11

end UnionClosedBoundary.FiniteMask
