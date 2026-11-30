import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape24 : OmissionShape := [(1, 0), (1, 0), (1, 1), (1, 1), (2, 1)]
def quickCertifiedShape24 : ShapeClosed := ⟨candidateShape24,.direct ⟨299,by decide +kernel⟩⟩

private def candidateShape25 : OmissionShape := [(1, 0), (1, 0), (1, 1), (1, 1), (3, 0)]
def quickCertifiedShape25 : ShapeClosed := ⟨candidateShape25,.direct ⟨235,by decide +kernel⟩⟩

private def candidateShape26 : OmissionShape := [(1, 0), (1, 0), (1, 1), (1, 2), (2, 0)]
def quickCertifiedShape26 : ShapeClosed := ⟨candidateShape26,.direct ⟨233,by decide +kernel⟩⟩

private def candidateShape27 : OmissionShape := [(1, 0), (1, 0), (1, 1), (2, 0), (2, 1)]
def quickCertifiedShape27 : ShapeClosed := ⟨candidateShape27,.direct ⟨280,by decide +kernel⟩⟩

private def candidateShape28 : OmissionShape := [(1, 0), (1, 0), (1, 1), (2, 0), (3, 0)]
def quickCertifiedShape28 : ShapeClosed := ⟨candidateShape28,.direct ⟨251,by decide +kernel⟩⟩

private def candidateShape29 : OmissionShape := [(1, 0), (1, 0), (1, 1), (2, 3)]
def quickCertifiedShape29 : ShapeClosed := ⟨candidateShape29,.direct ⟨457,by decide +kernel⟩⟩

private def candidateShape30 : OmissionShape := [(1, 0), (1, 0), (1, 1), (3, 2)]
def quickCertifiedShape30 : ShapeClosed := ⟨candidateShape30,.direct ⟨395,by decide +kernel⟩⟩

private def candidateShape31 : OmissionShape := [(1, 0), (1, 0), (1, 1), (4, 1)]
def quickCertifiedShape31 : ShapeClosed := ⟨candidateShape31,.direct ⟨319,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
