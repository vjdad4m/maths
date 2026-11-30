import CardinalityElevenFourTree57Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode57_43 : ShapeUnsat 11 elevenFourShape57 elevenFourFix57_43 := .leaf elevenFourCombo57_43 (lpPass_from_binaryGeneric elevenFourShape57 (shapeKnown 11 elevenFourShape57) elevenFourFix57_43 elevenFourCombo57_43 elevenFourMask57
    elevenFourMask57_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode57_43

end UnionClosedBoundary.FiniteMask
