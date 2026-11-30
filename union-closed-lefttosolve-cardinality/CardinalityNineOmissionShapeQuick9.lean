import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape72 : OmissionShape := [(1, 0), (1, 1), (4, 2)]
def quickCertifiedShape72 : ShapeClosed := ⟨candidateShape72,.direct ⟨399,by decide +kernel⟩⟩

private def candidateShape73 : OmissionShape := [(1, 0), (1, 1), (5, 1)]
def quickCertifiedShape73 : ShapeClosed := ⟨candidateShape73,.noFive (by decide +kernel)⟩

private def candidateShape74 : OmissionShape := [(1, 0), (1, 1), (6, 0)]
def quickCertifiedShape74 : ShapeClosed := ⟨candidateShape74,.noFive (by decide +kernel)⟩

private def candidateShape75 : OmissionShape := [(1, 0), (1, 2), (1, 2), (2, 0)]
def quickCertifiedShape75 : ShapeClosed := ⟨candidateShape75,.direct ⟨236,by decide +kernel⟩⟩

private def candidateShape76 : OmissionShape := [(1, 0), (1, 2), (2, 0), (2, 1)]
def quickCertifiedShape76 : ShapeClosed := ⟨candidateShape76,.direct ⟨284,by decide +kernel⟩⟩

private def candidateShape77 : OmissionShape := [(1, 0), (1, 2), (2, 0), (3, 0)]
def quickCertifiedShape77 : ShapeClosed := ⟨candidateShape77,.direct ⟨508,by decide +kernel⟩⟩

private def candidateShape78 : OmissionShape := [(1, 0), (1, 2), (2, 3)]
def quickCertifiedShape78 : ShapeClosed := ⟨candidateShape78,.direct ⟨460,by decide +kernel⟩⟩

private def candidateShape79 : OmissionShape := [(1, 0), (1, 2), (3, 2)]
def quickCertifiedShape79 : ShapeClosed := ⟨candidateShape79,.direct ⟨397,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
