import CardinalityElevenFourTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode57_10 : ShapeUnsat 11 elevenFourShape57 elevenFourFix57_10 := .leaf elevenFourCombo57_10 (lpPass_from_binaryGeneric elevenFourShape57 (shapeKnown 11 elevenFourShape57) elevenFourFix57_10 elevenFourCombo57_10 elevenFourMask57
    elevenFourMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode57_10

end UnionClosedBoundary.FiniteMask
