import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape104 : OmissionShape := [(1, 2), (1, 2), (2, 1)]
def quickCertifiedShape104 : ShapeClosed := ⟨candidateShape104,.direct ⟨310,by decide +kernel⟩⟩

private def candidateShape105 : OmissionShape := [(1, 2), (1, 2), (3, 0)]
def quickCertifiedShape105 : ShapeClosed := ⟨candidateShape105,.direct ⟨246,by decide +kernel⟩⟩

private def candidateShape106 : OmissionShape := [(1, 2), (1, 3), (2, 0)]
def quickCertifiedShape106 : ShapeClosed := ⟨candidateShape106,.direct ⟨502,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
