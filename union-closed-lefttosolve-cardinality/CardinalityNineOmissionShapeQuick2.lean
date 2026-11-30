import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape16 : OmissionShape := [(1, 0), (1, 0), (1, 0), (2, 1), (2, 1)]
def quickCertifiedShape16 : ShapeClosed := ⟨candidateShape16,.direct ⟨288,by decide +kernel⟩⟩

private def candidateShape17 : OmissionShape := [(1, 0), (1, 0), (1, 0), (2, 1), (3, 0)]
def quickCertifiedShape17 : ShapeClosed := ⟨candidateShape17,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape18 : OmissionShape := [(1, 0), (1, 0), (1, 0), (3, 0), (3, 0)]
def quickCertifiedShape18 : ShapeClosed := ⟨candidateShape18,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape19 : OmissionShape := [(1, 0), (1, 0), (1, 0), (3, 3)]
def quickCertifiedShape19 : ShapeClosed := ⟨candidateShape19,.direct ⟨455,by decide +kernel⟩⟩

private def candidateShape20 : OmissionShape := [(1, 0), (1, 0), (1, 0), (4, 2)]
def quickCertifiedShape20 : ShapeClosed := ⟨candidateShape20,.direct ⟨399,by decide +kernel⟩⟩

private def candidateShape21 : OmissionShape := [(1, 0), (1, 0), (1, 0), (5, 1)]
def quickCertifiedShape21 : ShapeClosed := ⟨candidateShape21,.noFive (by decide +kernel)⟩

private def candidateShape22 : OmissionShape := [(1, 0), (1, 0), (1, 0), (6, 0)]
def quickCertifiedShape22 : ShapeClosed := ⟨candidateShape22,.noFive (by decide +kernel)⟩

private def candidateShape23 : OmissionShape := [(1, 0), (1, 0), (1, 1), (1, 1), (1, 2)]
def quickCertifiedShape23 : ShapeClosed := ⟨candidateShape23,.direct ⟨425,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
