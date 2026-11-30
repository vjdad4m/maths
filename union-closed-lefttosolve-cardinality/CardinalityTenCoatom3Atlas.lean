import CardinalityTenManyLeafPart10
import CardinalityTenManyLeafPart11
import CardinalityTenManyLeafPart14
import CardinalityTenManyLeafPart15
import CardinalityTenManyLeafPart16
import CardinalityTenManyLeafPart17
import CardinalityTenManyLeafPart18
import CardinalityTenManyLeafPart19
import CardinalityTenManyLeafPart20
import CardinalityTenManyLeafPart21
import CardinalityTenManyLeafPart22
import CardinalityTenManyLeafPart23
import CardinalityTenManyLeafPart24
import CardinalityTenManyLeafPart25
import CardinalityTenManyLeafPart26
import CardinalityTenManyLeafPart8
import CardinalityTenManyLeafPart9
import CardinalityTenOrbitCert125
import CardinalityTenOrbitCert126
import CardinalityTenOrbitCert179
import CardinalityTenOrbitCert202
import CardinalityTenOrbitCert215
import CardinalityTenOrbitCert293
import CardinalityTenOrbitCert78
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

def tenCoatom3Boards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 3)

def tenCoatom3Atlas : List (Σ s : OmissionShape, ShapeUnsat 10 s []) := [
  ⟨tenLeafShape68, tenLeafProof68⟩,
  ⟨tenLeafShape69, tenLeafProof69⟩,
  ⟨tenLeafShape70, tenLeafProof70⟩,
  ⟨tenLeafShape71, tenLeafProof71⟩,
  ⟨tenLeafShape72, tenLeafProof72⟩,
  ⟨tenLeafShape73, tenLeafProof73⟩,
  ⟨tenLeafShape74, tenLeafProof74⟩,
  ⟨tenLeafShape75, tenLeafProof75⟩,
  ⟨tenLeafShape76, tenLeafProof76⟩,
  ⟨tenLeafShape77, tenLeafProof77⟩,
  ⟨tenOrbitShape78, tenOrbitProof78⟩,
  ⟨tenLeafShape79, tenLeafProof79⟩,
  ⟨tenLeafShape80, tenLeafProof80⟩,
  ⟨tenLeafShape81, tenLeafProof81⟩,
  ⟨tenLeafShape82, tenLeafProof82⟩,
  ⟨tenLeafShape83, tenLeafProof83⟩,
  ⟨tenLeafShape84, tenLeafProof84⟩,
  ⟨tenLeafShape85, tenLeafProof85⟩,
  ⟨tenLeafShape98, tenLeafProof98⟩,
  ⟨tenLeafShape99, tenLeafProof99⟩,
  ⟨tenLeafShape100, tenLeafProof100⟩,
  ⟨tenLeafShape101, tenLeafProof101⟩,
  ⟨tenLeafShape102, tenLeafProof102⟩,
  ⟨tenLeafShape103, tenLeafProof103⟩,
  ⟨tenLeafShape104, tenLeafProof104⟩,
  ⟨tenLeafShape105, tenLeafProof105⟩,
  ⟨tenLeafShape106, tenLeafProof106⟩,
  ⟨tenLeafShape107, tenLeafProof107⟩,
  ⟨tenLeafShape108, tenLeafProof108⟩,
  ⟨tenLeafShape109, tenLeafProof109⟩,
  ⟨tenLeafShape112, tenLeafProof112⟩,
  ⟨tenLeafShape113, tenLeafProof113⟩,
  ⟨tenLeafShape114, tenLeafProof114⟩,
  ⟨tenLeafShape115, tenLeafProof115⟩,
  ⟨tenLeafShape116, tenLeafProof116⟩,
  ⟨tenLeafShape117, tenLeafProof117⟩,
  ⟨tenLeafShape119, tenLeafProof119⟩,
  ⟨tenLeafShape120, tenLeafProof120⟩,
  ⟨tenLeafShape121, tenLeafProof121⟩,
  ⟨tenLeafShape122, tenLeafProof122⟩,
  ⟨tenLeafShape123, tenLeafProof123⟩,
  ⟨tenLeafShape124, tenLeafProof124⟩,
  ⟨tenOrbitShape125, tenOrbitProof125⟩,
  ⟨tenOrbitShape126, tenOrbitProof126⟩,
  ⟨tenLeafShape165, tenLeafProof165⟩,
  ⟨tenLeafShape166, tenLeafProof166⟩,
  ⟨tenLeafShape167, tenLeafProof167⟩,
  ⟨tenLeafShape168, tenLeafProof168⟩,
  ⟨tenLeafShape169, tenLeafProof169⟩,
  ⟨tenLeafShape170, tenLeafProof170⟩,
  ⟨tenLeafShape172, tenLeafProof172⟩,
  ⟨tenLeafShape173, tenLeafProof173⟩,
  ⟨tenLeafShape174, tenLeafProof174⟩,
  ⟨tenLeafShape175, tenLeafProof175⟩,
  ⟨tenLeafShape176, tenLeafProof176⟩,
  ⟨tenLeafShape177, tenLeafProof177⟩,
  ⟨tenLeafShape178, tenLeafProof178⟩,
  ⟨tenOrbitShape179, tenOrbitProof179⟩,
  ⟨tenLeafShape199, tenLeafProof199⟩,
  ⟨tenLeafShape200, tenLeafProof200⟩,
  ⟨tenLeafShape201, tenLeafProof201⟩,
  ⟨tenOrbitShape202, tenOrbitProof202⟩,
  ⟨tenOrbitShape215, tenOrbitProof215⟩,
  ⟨tenLeafShape285, tenLeafProof285⟩,
  ⟨tenLeafShape286, tenLeafProof286⟩,
  ⟨tenLeafShape287, tenLeafProof287⟩,
  ⟨tenLeafShape288, tenLeafProof288⟩,
  ⟨tenLeafShape290, tenLeafProof290⟩,
  ⟨tenLeafShape291, tenLeafProof291⟩,
  ⟨tenLeafShape292, tenLeafProof292⟩,
  ⟨tenOrbitShape293, tenOrbitProof293⟩,
  ⟨tenLeafShape306, tenLeafProof306⟩,
  ⟨tenLeafShape307, tenLeafProof307⟩,
  ⟨tenLeafShape314, tenLeafProof314⟩,
  ⟨tenLeafShape356, tenLeafProof356⟩
]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem tenCoatom3Atlas_covers : ∀ s∈tenCoatom3Boards,
    s ∈ (tenCoatom3Atlas.map Sigma.fst) := by decide +kernel

#print axioms tenCoatom3Atlas_covers
end UnionClosedBoundary.FiniteMask
