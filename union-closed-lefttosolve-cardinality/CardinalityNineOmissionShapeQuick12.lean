import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape96 : OmissionShape := [(1, 1), (1, 2), (1, 3)]
def quickCertifiedShape96 : ShapeClosed := ⟨candidateShape96,.direct ⟨474,by decide +kernel⟩⟩

private def candidateShape97 : OmissionShape := [(1, 1), (1, 2), (2, 0), (2, 0)]
def quickCertifiedShape97 : ShapeClosed := ⟨candidateShape97,.direct ⟨186,by decide +kernel⟩⟩

private def candidateShape98 : OmissionShape := [(1, 1), (1, 2), (2, 2)]
def quickCertifiedShape98 : ShapeClosed := ⟨candidateShape98,.direct ⟨410,by decide +kernel⟩⟩

private def candidateShape99 : OmissionShape := [(1, 1), (1, 2), (3, 1)]
def quickCertifiedShape99 : ShapeClosed := ⟨candidateShape99,.direct ⟨314,by decide +kernel⟩⟩

private def candidateShape100 : OmissionShape := [(1, 1), (1, 2), (4, 0)]
def quickCertifiedShape100 : ShapeClosed := ⟨candidateShape100,.direct ⟨251,by decide +kernel⟩⟩

private def candidateShape101 : OmissionShape := [(1, 1), (1, 3), (2, 1)]
def quickCertifiedShape101 : ShapeClosed := ⟨candidateShape101,.direct ⟨314,by decide +kernel⟩⟩

private def candidateShape102 : OmissionShape := [(1, 1), (1, 3), (3, 0)]
def quickCertifiedShape102 : ShapeClosed := ⟨candidateShape102,.direct ⟨250,by decide +kernel⟩⟩

private def candidateShape103 : OmissionShape := [(1, 2), (1, 2), (1, 2)]
def quickCertifiedShape103 : ShapeClosed := ⟨candidateShape103,.direct ⟨438,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
