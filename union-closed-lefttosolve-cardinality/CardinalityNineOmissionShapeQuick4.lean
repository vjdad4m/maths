import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape32 : OmissionShape := [(1, 0), (1, 0), (1, 1), (5, 0)]
def quickCertifiedShape32 : ShapeClosed := ⟨candidateShape32,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape33 : OmissionShape := [(1, 0), (1, 0), (1, 2), (2, 0), (2, 0)]
def quickCertifiedShape33 : ShapeClosed := ⟨candidateShape33,.direct ⟨184,by decide +kernel⟩⟩

private def candidateShape34 : OmissionShape := [(1, 0), (1, 0), (1, 2), (2, 2)]
def quickCertifiedShape34 : ShapeClosed := ⟨candidateShape34,.direct ⟨409,by decide +kernel⟩⟩

private def candidateShape35 : OmissionShape := [(1, 0), (1, 0), (1, 2), (3, 1)]
def quickCertifiedShape35 : ShapeClosed := ⟨candidateShape35,.direct ⟨315,by decide +kernel⟩⟩

private def candidateShape36 : OmissionShape := [(1, 0), (1, 0), (1, 2), (4, 0)]
def quickCertifiedShape36 : ShapeClosed := ⟨candidateShape36,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape37 : OmissionShape := [(1, 0), (1, 0), (1, 3), (3, 0)]
def quickCertifiedShape37 : ShapeClosed := ⟨candidateShape37,.direct ⟨251,by decide +kernel⟩⟩

private def candidateShape38 : OmissionShape := [(1, 0), (1, 0), (2, 0), (2, 0), (2, 1)]
def quickCertifiedShape38 : ShapeClosed := ⟨candidateShape38,.direct ⟨276,by decide +kernel⟩⟩

private def candidateShape39 : OmissionShape := [(1, 0), (1, 0), (2, 0), (2, 0), (3, 0)]
def quickCertifiedShape39 : ShapeClosed := ⟨candidateShape39,.direct ⟨511,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
