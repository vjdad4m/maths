import CardinalityElevenFourTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode57_22 : ShapeUnsat 11 elevenFourShape57 elevenFourFix57_22 := .leaf elevenFourCombo57_22 (lpPass_from_binaryGeneric elevenFourShape57 (shapeKnown 11 elevenFourShape57) elevenFourFix57_22 elevenFourCombo57_22 elevenFourMask57
    elevenFourMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode57_22

end UnionClosedBoundary.FiniteMask
