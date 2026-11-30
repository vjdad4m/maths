import CardinalityElevenThreeTree65Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode65_4 : ShapeUnsat 11 elevenThreeShape65 elevenThreeFix65_4 := .leaf elevenThreeCombo65_4 (lpPass_from_binaryGeneric elevenThreeShape65 (shapeKnown 11 elevenThreeShape65) elevenThreeFix65_4 elevenThreeCombo65_4 elevenThreeMask65
    elevenThreeMask65_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode65_4

end UnionClosedBoundary.FiniteMask
