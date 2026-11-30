import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape56 : OmissionShape := [(1, 0), (1, 1), (1, 1), (1, 1), (2, 0)]
def quickCertifiedShape56 : ShapeClosed := ⟨candidateShape56,.direct ⟨213,by decide +kernel⟩⟩

private def candidateShape57 : OmissionShape := [(1, 0), (1, 1), (1, 1), (2, 0), (2, 0)]
def quickCertifiedShape57 : ShapeClosed := ⟨candidateShape57,.direct ⟨180,by decide +kernel⟩⟩

private def candidateShape58 : OmissionShape := [(1, 0), (1, 1), (1, 1), (2, 2)]
def quickCertifiedShape58 : ShapeClosed := ⟨candidateShape58,.direct ⟨405,by decide +kernel⟩⟩

private def candidateShape59 : OmissionShape := [(1, 0), (1, 1), (1, 1), (3, 1)]
def quickCertifiedShape59 : ShapeClosed := ⟨candidateShape59,.direct ⟨309,by decide +kernel⟩⟩

private def candidateShape60 : OmissionShape := [(1, 0), (1, 1), (1, 1), (4, 0)]
def quickCertifiedShape60 : ShapeClosed := ⟨candidateShape60,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape61 : OmissionShape := [(1, 0), (1, 1), (1, 2), (1, 2)]
def quickCertifiedShape61 : ShapeClosed := ⟨candidateShape61,.direct ⟨436,by decide +kernel⟩⟩

private def candidateShape62 : OmissionShape := [(1, 0), (1, 1), (1, 2), (2, 1)]
def quickCertifiedShape62 : ShapeClosed := ⟨candidateShape62,.direct ⟨309,by decide +kernel⟩⟩

private def candidateShape63 : OmissionShape := [(1, 0), (1, 1), (1, 2), (3, 0)]
def quickCertifiedShape63 : ShapeClosed := ⟨candidateShape63,.direct ⟨245,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
