import CardinalityNineOmissionShapeChecker

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private def candidateShape48 : OmissionShape := [(1, 0), (1, 0), (3, 0), (3, 1)]
private def shapeData48 : ShapeCheckData where
  pair := fun _ _ => 512
  six := fun _ _ _ => 512
  five := fun _ _ _ _ => 512
def quickCertifiedShape48 : ShapeClosed := ⟨candidateShape48,shapePairFromCheck _ shapeData48 (by decide +kernel)⟩

private def candidateShape49 : OmissionShape := [(1, 0), (1, 0), (3, 0), (4, 0)]
private def shapeData49 : ShapeCheckData where
  pair := fun _ _ => 512
  six := fun _ _ _ => 512
  five := fun _ _ _ _ => 512
def quickCertifiedShape49 : ShapeClosed := ⟨candidateShape49,shapePairFromCheck _ shapeData49 (by decide +kernel)⟩

private def candidateShape50 : OmissionShape := [(1, 0), (1, 0), (3, 4)]
private def shapeData50 : ShapeCheckData where
  pair := fun _ _ => 512
  six := fun _ _ _ => 512
  five := fun _ _ _ _ => 512
def quickCertifiedShape50 : ShapeClosed := ⟨candidateShape50,shapePairFromCheck _ shapeData50 (by decide +kernel)⟩

private def candidateShape51 : OmissionShape := [(1, 0), (1, 0), (4, 3)]
def quickCertifiedShape51 : ShapeClosed := ⟨candidateShape51,.noSix (by decide +kernel)⟩

private def candidateShape52 : OmissionShape := [(1, 0), (1, 0), (5, 2)]
def quickCertifiedShape52 : ShapeClosed := ⟨candidateShape52,.noSix (by decide +kernel)⟩

private def candidateShape53 : OmissionShape := [(1, 0), (1, 0), (6, 1)]
def quickCertifiedShape53 : ShapeClosed := ⟨candidateShape53,.noSix (by decide +kernel)⟩

private def candidateShape54 : OmissionShape := [(1, 0), (1, 0), (7, 0)]
def quickCertifiedShape54 : ShapeClosed := ⟨candidateShape54,.noSix (by decide +kernel)⟩

private def candidateShape55 : OmissionShape := [(1, 0), (1, 1), (1, 1), (1, 1), (1, 1)]
def quickCertifiedShape55 : ShapeClosed := ⟨candidateShape55,.direct ⟨341,by decide +kernel⟩⟩

end UnionClosedBoundary.NineMask
