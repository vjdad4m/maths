import CardinalityTenOrbitCert13
import CardinalityTenOrbitCert24
import CardinalityTenOrbitCert4
import CardinalityTenOrbitCert5
import CardinalityTenOrbitCert7
import CardinalityTenOrbitCert8
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom7Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 7)

def tenCoatom7Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenOrbitShape4, tenOrbitProof4⟩,
  ⟨tenOrbitShape5, tenOrbitProof5⟩,
  ⟨tenOrbitShape7, tenOrbitProof7⟩,
  ⟨tenOrbitShape8, tenOrbitProof8⟩,
  ⟨tenOrbitShape13, tenOrbitProof13⟩,
  ⟨tenOrbitShape24, tenOrbitProof24⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom7Atlas_covers : ∀ s∈tenCoatom7Boards,
    s ∈ (tenCoatom7Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom7Atlas_covers
end UnionClosedBoundary.FiniteMask
