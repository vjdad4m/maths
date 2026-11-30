import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
theorem tenOmissionShapeCount : (NineMask.omissionShapeChoices 10 10 0).length = 500 :=
  by decide +kernel

#print axioms tenOmissionShapeCount
end UnionClosedBoundary
