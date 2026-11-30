import CardinalityElevenFourTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode57_40 : ShapeUnsat 11 elevenFourShape57 elevenFourFix57_40 := .leaf elevenFourCombo57_40 (lpPass_from_binaryGeneric elevenFourShape57 (shapeKnown 11 elevenFourShape57) elevenFourFix57_40 elevenFourCombo57_40 elevenFourMask57
    elevenFourMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode57_40

end UnionClosedBoundary.FiniteMask
