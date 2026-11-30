import CardinalityElevenFourTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode57_13 : ShapeUnsat 11 elevenFourShape57 elevenFourFix57_13 := .leaf elevenFourCombo57_13 (lpPass_from_binaryGeneric elevenFourShape57 (shapeKnown 11 elevenFourShape57) elevenFourFix57_13 elevenFourCombo57_13 elevenFourMask57
    elevenFourMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode57_13

end UnionClosedBoundary.FiniteMask
