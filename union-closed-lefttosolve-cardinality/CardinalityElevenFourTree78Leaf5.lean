import CardinalityElevenFourTree78Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourNode78_5 : ShapeUnsat 11 elevenFourShape78 elevenFourFix78_5 := .leaf elevenFourCombo78_5 (lpPass_from_binaryGeneric elevenFourShape78 (shapeKnown 11 elevenFourShape78) elevenFourFix78_5 elevenFourCombo78_5 elevenFourMask78
    elevenFourMask78_checked (by decide +kernel) (by decide +kernel))
#print axioms elevenFourNode78_5

end UnionClosedBoundary.FiniteMask
