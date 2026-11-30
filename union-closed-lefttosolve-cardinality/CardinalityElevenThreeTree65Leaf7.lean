import CardinalityElevenThreeTree65Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeNode65_7 : ShapeUnsat 11 elevenThreeShape65 elevenThreeFix65_7 := .leaf elevenThreeCombo65_7 (lpPass_from_binaryGeneric elevenThreeShape65 (shapeKnown 11 elevenThreeShape65) elevenThreeFix65_7 elevenThreeCombo65_7 elevenThreeMask65
    elevenThreeMask65_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenThreeNode65_7

end UnionClosedBoundary.FiniteMask
