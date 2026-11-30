import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape8 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 1), (2, 2)]
def quickCertifiedShape8 : ShapeClosed := ⟨candidateShape8,.direct ⟨403,by decide +kernel⟩⟩

private def candidateShape9 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 1), (3, 1)]
def quickCertifiedShape9 : ShapeClosed := ⟨candidateShape9,.direct ⟨311,by decide +kernel⟩⟩

private def candidateShape10 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 1), (4, 0)]
def quickCertifiedShape10 : ShapeClosed := ⟨candidateShape10,.direct ⟨511,by decide +kernel⟩⟩

private def candidateShape11 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 2), (2, 1)]
def quickCertifiedShape11 : ShapeClosed := ⟨candidateShape11,.direct ⟨307,by decide +kernel⟩⟩

private def candidateShape12 : OmissionShape := [(1, 0), (1, 0), (1, 0), (1, 2), (3, 0)]
def quickCertifiedShape12 : ShapeClosed := ⟨candidateShape12,.direct ⟨247,by decide +kernel⟩⟩

private def candidateShape13 : OmissionShape := [(1, 0), (1, 0), (1, 0), (2, 0), (2, 2)]
def quickCertifiedShape13 : ShapeClosed := ⟨candidateShape13,.direct ⟨415,by decide +kernel⟩⟩

private def candidateShape14 : OmissionShape := [(1, 0), (1, 0), (1, 0), (2, 0), (3, 1)]
def quickCertifiedShape14 : ShapeClosed := ⟨candidateShape14,.direct ⟨319,by decide +kernel⟩⟩

private def candidateShape15 : OmissionShape := [(1, 0), (1, 0), (1, 0), (2, 0), (4, 0)]
def quickCertifiedShape15 : ShapeClosed := ⟨candidateShape15,.direct ⟨511,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
