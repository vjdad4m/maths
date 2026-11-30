import CardinalityElevenThreeTree83Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode83_2 : ShapeUnsat 11 elevenThreeShape83 elevenThreeFix83_2 := .leaf elevenThreeCombo83_2 (lpPass_from_binaryGeneric elevenThreeShape83 (shapeKnown 11 elevenThreeShape83) elevenThreeFix83_2 elevenThreeCombo83_2 elevenThreeMask83
    elevenThreeMask83_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode83_2

end UnionClosedBoundary.FiniteMask
