import CardinalityTenManyLeafPart0
import CardinalityTenManyLeafPart1
import CardinalityTenManyLeafPart12
import CardinalityTenManyLeafPart13
import CardinalityTenManyLeafPart19
import CardinalityTenManyLeafPart2
import CardinalityTenManyLeafPart23
import CardinalityTenManyLeafPart3
import CardinalityTenManyLeafPart5
import CardinalityTenManyLeafPart6
import CardinalityTenOrbitCert20
import CardinalityTenOrbitCert34
import CardinalityTenOrbitCert35
import CardinalityTenOrbitCert52
import CardinalityTenOrbitCert59
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom5Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 5)

def tenCoatom5Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenLeafShape18, tenLeafProof18⟩,
  ⟨tenLeafShape19, tenLeafProof19⟩,
  ⟨tenOrbitShape20, tenOrbitProof20⟩,
  ⟨tenLeafShape21, tenLeafProof21⟩,
  ⟨tenLeafShape22, tenLeafProof22⟩,
  ⟨tenLeafShape23, tenLeafProof23⟩,
  ⟨tenLeafShape27, tenLeafProof27⟩,
  ⟨tenLeafShape28, tenLeafProof28⟩,
  ⟨tenLeafShape29, tenLeafProof29⟩,
  ⟨tenLeafShape30, tenLeafProof30⟩,
  ⟨tenLeafShape32, tenLeafProof32⟩,
  ⟨tenLeafShape33, tenLeafProof33⟩,
  ⟨tenOrbitShape34, tenOrbitProof34⟩,
  ⟨tenOrbitShape35, tenOrbitProof35⟩,
  ⟨tenLeafShape49, tenLeafProof49⟩,
  ⟨tenLeafShape50, tenLeafProof50⟩,
  ⟨tenLeafShape51, tenLeafProof51⟩,
  ⟨tenOrbitShape52, tenOrbitProof52⟩,
  ⟨tenOrbitShape59, tenOrbitProof59⟩,
  ⟨tenLeafShape87, tenLeafProof87⟩,
  ⟨tenLeafShape88, tenLeafProof88⟩,
  ⟨tenLeafShape93, tenLeafProof93⟩,
  ⟨tenLeafShape160, tenLeafProof160⟩,
  ⟨tenLeafShape282, tenLeafProof282⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom5Atlas_covers : ∀ s∈tenCoatom5Boards,
    s ∈ (tenCoatom5Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom5Atlas_covers
end UnionClosedBoundary.FiniteMask
