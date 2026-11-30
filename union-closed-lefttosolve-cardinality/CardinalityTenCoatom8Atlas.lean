import CardinalityTenOrbitCert2
import CardinalityTenOrbitCert3
import CardinalityTenOrbitCert6
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom8Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 8)

def tenCoatom8Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenOrbitShape2, tenOrbitProof2⟩,
  ⟨tenOrbitShape3, tenOrbitProof3⟩,
  ⟨tenOrbitShape6, tenOrbitProof6⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom8Atlas_covers : ∀ s∈tenCoatom8Boards,
    s ∈ (tenCoatom8Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom8Atlas_covers
end UnionClosedBoundary.FiniteMask
