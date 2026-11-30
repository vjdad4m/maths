import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape80 : OmissionShape := [(1, 0), (1, 2), (4, 1)]
def quickCertifiedShape80 : ShapeClosed := ⟨candidateShape80,.direct ⟨317,by decide +kernel⟩⟩

private def candidateShape81 : OmissionShape := [(1, 0), (1, 2), (5, 0)]
def quickCertifiedShape81 : ShapeClosed := ⟨candidateShape81,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape82 : OmissionShape := [(1, 0), (1, 3), (2, 2)]
def quickCertifiedShape82 : ShapeClosed := ⟨candidateShape82,.direct ⟨412,by decide +kernel⟩⟩

private def candidateShape83 : OmissionShape := [(1, 0), (1, 3), (3, 1)]
def quickCertifiedShape83 : ShapeClosed := ⟨candidateShape83,.direct ⟨317,by decide +kernel⟩⟩

private def candidateShape84 : OmissionShape := [(1, 0), (1, 3), (4, 0)]
def quickCertifiedShape84 : ShapeClosed := ⟨candidateShape84,.direct ⟨253,by decide +kernel⟩⟩

private def candidateShape85 : OmissionShape := [(1, 0), (1, 4), (3, 0)]
def quickCertifiedShape85 : ShapeClosed := ⟨candidateShape85,.direct ⟨253,by decide +kernel⟩⟩

private def candidateShape86 : OmissionShape := [(1, 1), (1, 1), (1, 1), (1, 2)]
def quickCertifiedShape86 : ShapeClosed := ⟨candidateShape86,.direct ⟨426,by decide +kernel⟩⟩

private def candidateShape87 : OmissionShape := [(1, 1), (1, 1), (1, 1), (2, 1)]
def quickCertifiedShape87 : ShapeClosed := ⟨candidateShape87,.direct ⟨298,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
