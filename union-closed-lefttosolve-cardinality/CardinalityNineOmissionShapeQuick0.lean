import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape0 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (3, 1)]
def quickCertifiedShape0 : ShapeClosed := ⟨candidateShape0,.direct ⟨319,by decide +kernel⟩⟩

private def candidateShape1 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (4, 0)]
def quickCertifiedShape1 : ShapeClosed := ⟨candidateShape1,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape2 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (2, 1)]
def quickCertifiedShape2 : ShapeClosed := ⟨candidateShape2,.direct ⟨288,by decide +kernel⟩⟩

private def candidateShape3 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (1, 1), (3, 0)]
def quickCertifiedShape3 : ShapeClosed := ⟨candidateShape3,.direct ⟨239,by decide +kernel⟩⟩

private def candidateShape4 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (3, 0)]
def quickCertifiedShape4 : ShapeClosed := ⟨candidateShape4,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape5 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (3, 2)]
def quickCertifiedShape5 : ShapeClosed := ⟨candidateShape5,.direct ⟨399,by decide +kernel⟩⟩

private def candidateShape6 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (4, 1)]
def quickCertifiedShape6 : ShapeClosed := ⟨candidateShape6,.direct ⟨319,by decide +kernel⟩⟩

private def candidateShape7 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 0), (5, 0)]
def quickCertifiedShape7 : ShapeClosed := ⟨candidateShape7,.direct ⟨511,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
