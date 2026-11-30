import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape40 : OmissionShape := [(1, 0), (1, 0), (2, 0), (2, 3)]
def quickCertifiedShape40 : ShapeClosed := ⟨candidateShape40,.direct ⟨463,by decide +kernel⟩⟩

private def candidateShape41 : OmissionShape := [(1, 0), (1, 0), (2, 0), (3, 2)]
def quickCertifiedShape41 : ShapeClosed := ⟨candidateShape41,.direct ⟨415,by decide +kernel⟩⟩

private def candidateShape42 : OmissionShape := [(1, 0), (1, 0), (2, 0), (4, 1)]
def quickCertifiedShape42 : ShapeClosed := ⟨candidateShape42,.direct ⟨383,by decide +kernel⟩⟩

private def candidateShape43 : OmissionShape := [(1, 0), (1, 0), (2, 0), (5, 0)]
def quickCertifiedShape43 : ShapeClosed := ⟨candidateShape43,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape44 : OmissionShape := [(1, 0), (1, 0), (2, 1), (2, 2)]
def quickCertifiedShape44 : ShapeClosed := ⟨candidateShape44,.direct ⟨405,by decide +kernel⟩⟩

private def candidateShape45 : OmissionShape := [(1, 0), (1, 0), (2, 1), (3, 1)]
def quickCertifiedShape45 : ShapeClosed := ⟨candidateShape45,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape46 : OmissionShape := [(1, 0), (1, 0), (2, 1), (4, 0)]
def quickCertifiedShape46 : ShapeClosed := ⟨candidateShape46,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape47 : OmissionShape := [(1, 0), (1, 0), (2, 2), (3, 0)]
def quickCertifiedShape47 : ShapeClosed := ⟨candidateShape47,.direct ⟨499,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
