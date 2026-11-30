import CardinalityTenManyLeafPart12
import CardinalityTenManyLeafPart13
import CardinalityTenManyLeafPart14
import CardinalityTenManyLeafPart16
import CardinalityTenManyLeafPart19
import CardinalityTenManyLeafPart20
import CardinalityTenManyLeafPart21
import CardinalityTenManyLeafPart23
import CardinalityTenManyLeafPart24
import CardinalityTenManyLeafPart25
import CardinalityTenManyLeafPart3
import CardinalityTenManyLeafPart4
import CardinalityTenManyLeafPart5
import CardinalityTenManyLeafPart6
import CardinalityTenManyLeafPart7
import CardinalityTenManyLeafPart8
import CardinalityTenOrbitCert111
import CardinalityTenOrbitCert118
import CardinalityTenOrbitCert42
import CardinalityTenOrbitCert66
import CardinalityTenOrbitCert67
import CardinalityTenOrbitCert97
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom4Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 4)

def tenCoatom4Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenLeafShape36, tenLeafProof36⟩,
  ⟨tenLeafShape37, tenLeafProof37⟩,
  ⟨tenLeafShape38, tenLeafProof38⟩,
  ⟨tenLeafShape39, tenLeafProof39⟩,
  ⟨tenLeafShape40, tenLeafProof40⟩,
  ⟨tenLeafShape41, tenLeafProof41⟩,
  ⟨tenOrbitShape42, tenOrbitProof42⟩,
  ⟨tenLeafShape43, tenLeafProof43⟩,
  ⟨tenLeafShape44, tenLeafProof44⟩,
  ⟨tenLeafShape45, tenLeafProof45⟩,
  ⟨tenLeafShape46, tenLeafProof46⟩,
  ⟨tenLeafShape47, tenLeafProof47⟩,
  ⟨tenLeafShape53, tenLeafProof53⟩,
  ⟨tenLeafShape54, tenLeafProof54⟩,
  ⟨tenLeafShape55, tenLeafProof55⟩,
  ⟨tenLeafShape56, tenLeafProof56⟩,
  ⟨tenLeafShape57, tenLeafProof57⟩,
  ⟨tenLeafShape58, tenLeafProof58⟩,
  ⟨tenLeafShape60, tenLeafProof60⟩,
  ⟨tenLeafShape61, tenLeafProof61⟩,
  ⟨tenLeafShape62, tenLeafProof62⟩,
  ⟨tenLeafShape63, tenLeafProof63⟩,
  ⟨tenLeafShape64, tenLeafProof64⟩,
  ⟨tenLeafShape65, tenLeafProof65⟩,
  ⟨tenOrbitShape66, tenOrbitProof66⟩,
  ⟨tenOrbitShape67, tenOrbitProof67⟩,
  ⟨tenLeafShape89, tenLeafProof89⟩,
  ⟨tenLeafShape90, tenLeafProof90⟩,
  ⟨tenLeafShape91, tenLeafProof91⟩,
  ⟨tenLeafShape92, tenLeafProof92⟩,
  ⟨tenLeafShape94, tenLeafProof94⟩,
  ⟨tenLeafShape95, tenLeafProof95⟩,
  ⟨tenLeafShape96, tenLeafProof96⟩,
  ⟨tenOrbitShape97, tenOrbitProof97⟩,
  ⟨tenLeafShape110, tenLeafProof110⟩,
  ⟨tenOrbitShape111, tenOrbitProof111⟩,
  ⟨tenOrbitShape118, tenOrbitProof118⟩,
  ⟨tenLeafShape161, tenLeafProof161⟩,
  ⟨tenLeafShape162, tenLeafProof162⟩,
  ⟨tenLeafShape163, tenLeafProof163⟩,
  ⟨tenLeafShape164, tenLeafProof164⟩,
  ⟨tenLeafShape171, tenLeafProof171⟩,
  ⟨tenLeafShape198, tenLeafProof198⟩,
  ⟨tenLeafShape283, tenLeafProof283⟩,
  ⟨tenLeafShape284, tenLeafProof284⟩,
  ⟨tenLeafShape289, tenLeafProof289⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom4Atlas_covers : ∀ s∈tenCoatom4Boards,
    s ∈ (tenCoatom4Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom4Atlas_covers
end UnionClosedBoundary.FiniteMask
