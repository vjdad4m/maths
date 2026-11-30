import CardinalityElevenThreeTree83Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode83_3 : ShapeUnsat 11 elevenThreeShape83 elevenThreeFix83_3 := .leaf elevenThreeCombo83_3 (lpPass_from_binaryGeneric elevenThreeShape83 (shapeKnown 11 elevenThreeShape83) elevenThreeFix83_3 elevenThreeCombo83_3 elevenThreeMask83
    elevenThreeMask83_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode83_3

end UnionClosedBoundary.FiniteMask
