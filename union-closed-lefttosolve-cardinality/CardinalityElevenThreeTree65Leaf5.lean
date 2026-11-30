import CardinalityElevenThreeTree65Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode65_5 : ShapeUnsat 11 elevenThreeShape65 elevenThreeFix65_5 := .leaf elevenThreeCombo65_5 (lpPass_from_binaryGeneric elevenThreeShape65 (shapeKnown 11 elevenThreeShape65) elevenThreeFix65_5 elevenThreeCombo65_5 elevenThreeMask65
    elevenThreeMask65_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode65_5

end UnionClosedBoundary.FiniteMask
