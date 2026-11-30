import CardinalityTenManyLeafPart0
import CardinalityTenManyLeafPart1
import CardinalityTenManyLeafPart12
import CardinalityTenManyLeafPart5
import CardinalityTenOrbitCert10
import CardinalityTenOrbitCert16
import CardinalityTenOrbitCert17
import CardinalityTenOrbitCert26
import CardinalityTenOrbitCert31
import CardinalityTenOrbitCert9
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom6Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 6)

def tenCoatom6Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenOrbitShape9, tenOrbitProof9⟩,
  ⟨tenOrbitShape10, tenOrbitProof10⟩,
  ⟨tenLeafShape11, tenLeafProof11⟩,
  ⟨tenLeafShape12, tenLeafProof12⟩,
  ⟨tenLeafShape14, tenLeafProof14⟩,
  ⟨tenLeafShape15, tenLeafProof15⟩,
  ⟨tenOrbitShape16, tenOrbitProof16⟩,
  ⟨tenOrbitShape17, tenOrbitProof17⟩,
  ⟨tenLeafShape25, tenLeafProof25⟩,
  ⟨tenOrbitShape26, tenOrbitProof26⟩,
  ⟨tenOrbitShape31, tenOrbitProof31⟩,
  ⟨tenLeafShape48, tenLeafProof48⟩,
  ⟨tenLeafShape86, tenLeafProof86⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom6Atlas_covers : ∀ s∈tenCoatom6Boards,
    s ∈ (tenCoatom6Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom6Atlas_covers
end UnionClosedBoundary.FiniteMask
