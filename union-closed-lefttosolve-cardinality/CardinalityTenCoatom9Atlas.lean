import CardinalityTenOrbitCert1
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom9Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 9)

def tenCoatom9Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenOrbitShape1, tenOrbitProof1⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom9Atlas_covers : ∀ s∈tenCoatom9Boards,
    s ∈ (tenCoatom9Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom9Atlas_covers
end UnionClosedBoundary.FiniteMask
