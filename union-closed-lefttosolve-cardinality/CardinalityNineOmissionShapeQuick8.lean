import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape64 : OmissionShape := [(1, 0), (1, 1), (2, 0), (2, 0), (2, 0)]
def quickCertifiedShape64 : ShapeClosed := ⟨candidateShape64,.direct ⟨172,by decide +kernel⟩⟩

private def candidateShape65 : OmissionShape := [(1, 0), (1, 1), (2, 0), (2, 2)]
def quickCertifiedShape65 : ShapeClosed := ⟨candidateShape65,.direct ⟨397,by decide +kernel⟩⟩

private def candidateShape66 : OmissionShape := [(1, 0), (1, 1), (2, 0), (3, 1)]
def quickCertifiedShape66 : ShapeClosed := ⟨candidateShape66,.direct ⟨381,by decide +kernel⟩⟩

private def candidateShape67 : OmissionShape := [(1, 0), (1, 1), (2, 0), (4, 0)]
def quickCertifiedShape67 : ShapeClosed := ⟨candidateShape67,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape68 : OmissionShape := [(1, 0), (1, 1), (2, 1), (2, 1)]
def quickCertifiedShape68 : ShapeClosed := ⟨candidateShape68,.direct ⟨292,by decide +kernel⟩⟩

private def candidateShape69 : OmissionShape := [(1, 0), (1, 1), (2, 1), (3, 0)]
def quickCertifiedShape69 : ShapeClosed := ⟨candidateShape69,.direct ⟨508,by decide +kernel⟩⟩

private def candidateShape70 : OmissionShape := [(1, 0), (1, 1), (3, 0), (3, 0)]
def quickCertifiedShape70 : ShapeClosed := ⟨candidateShape70,.direct ⟨508,by decide +kernel⟩⟩

private def candidateShape71 : OmissionShape := [(1, 0), (1, 1), (3, 3)]
def quickCertifiedShape71 : ShapeClosed := ⟨candidateShape71,.direct ⟨453,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
