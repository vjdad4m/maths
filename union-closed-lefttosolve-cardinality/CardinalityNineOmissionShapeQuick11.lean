import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape88 : OmissionShape := [(1, 1), (1, 1), (1, 1), (3, 0)]
def quickCertifiedShape88 : ShapeClosed := ⟨candidateShape88,.direct ⟨234,by decide +kernel⟩⟩

private def candidateShape89 : OmissionShape := [(1, 1), (1, 1), (1, 2), (2, 0)]
def quickCertifiedShape89 : ShapeClosed := ⟨candidateShape89,.direct ⟨234,by decide +kernel⟩⟩

private def candidateShape90 : OmissionShape := [(1, 1), (1, 1), (2, 0), (2, 1)]
def quickCertifiedShape90 : ShapeClosed := ⟨candidateShape90,.direct ⟨282,by decide +kernel⟩⟩

private def candidateShape91 : OmissionShape := [(1, 1), (1, 1), (2, 0), (3, 0)]
def quickCertifiedShape91 : ShapeClosed := ⟨candidateShape91,.direct ⟨506,by decide +kernel⟩⟩

private def candidateShape92 : OmissionShape := [(1, 1), (1, 1), (2, 3)]
def quickCertifiedShape92 : ShapeClosed := ⟨candidateShape92,.direct ⟨458,by decide +kernel⟩⟩

private def candidateShape93 : OmissionShape := [(1, 1), (1, 1), (3, 2)]
def quickCertifiedShape93 : ShapeClosed := ⟨candidateShape93,.direct ⟨394,by decide +kernel⟩⟩

private def candidateShape94 : OmissionShape := [(1, 1), (1, 1), (4, 1)]
def quickCertifiedShape94 : ShapeClosed := ⟨candidateShape94,.direct ⟨319,by decide +kernel⟩⟩

private def candidateShape95 : OmissionShape := [(1, 1), (1, 1), (5, 0)]
def quickCertifiedShape95 : ShapeClosed := ⟨candidateShape95,.direct ⟨511,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
