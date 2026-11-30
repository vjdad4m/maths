import CardinalityTenOneCoatomPart0
import CardinalityTenOneCoatomPart1
import CardinalityTenOneCoatomPart2
import CardinalityTenOneCoatomPart3
import CardinalityTenOneCoatomPart4
import CardinalityTenOneCoatomPart5
import CardinalityTenOneCoatomPart6
import CardinalityTenOneCoatomPart7
import CardinalityTenOneCoatomPart8
import CardinalityTenOneCoatomPart9
import CardinalityTenOneCoatomPart10
import CardinalityTenOneCoatomPart11
import CardinalityTenOneCoatomPart12
import CardinalityTenOneCoatomPart13
import CardinalityTenOneCoatomPart14
import CardinalityTenOneCoatomPart15
import CardinalityTenOneCoatomPart16
import CardinalityTenOneCoatomPart17
import CardinalityTenOneCoatomPart18
import CardinalityTenOneCoatomPart19
import CardinalityTenOneCoatomPart20
import CardinalityTenOneCoatomPart21
import CardinalityTenOneCoatomPart22
import CardinalityTenOneCoatomPart23
import CardinalityTenOneCoatomPart24
import CardinalityTenOneCoatomPart25
import CardinalityTenOneCoatomPart26
import CardinalityTenOneCoatomPart27
import CardinalityTenOneCoatomPart28
import CardinalityTenOneCoatomPart29
import CardinalityTenOneCoatomPart30
import CardinalityTenOneCoatomPart31
import CardinalityNineOmissionShapeEnumeration
import CardinalityTenOneCoatomCuts

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape omissionShapeChoices)

structure TenOneCoatomBoard where
  s : OmissionShape
  proof : LPProof 10 s (shapeKnown 10 s) []

def tenOneCoatomBoards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 1)

def tenOneCoatomAtlas : List TenOneCoatomBoard := [
  ⟨tenOneShape0,tenOneProof0⟩,
  ⟨tenOneShape1,tenOneProof1⟩,
  ⟨tenOneShape2,tenOneProof2⟩,
  ⟨tenOneShape3,tenOneProof3⟩,
  ⟨tenOneShape4,tenOneProof4⟩,
  ⟨tenOneShape5,tenOneProof5⟩,
  ⟨tenOneShape6,tenOneProof6⟩,
  ⟨tenOneShape7,tenOneProof7⟩,
  ⟨tenOneShape8,tenOneProof8⟩,
  ⟨tenOneShape9,tenOneProof9⟩,
  ⟨tenOneShape10,tenOneProof10⟩,
  ⟨tenOneShape11,tenOneProof11⟩,
  ⟨tenOneShape12,tenOneProof12⟩,
  ⟨tenOneShape13,tenOneProof13⟩,
  ⟨tenOneShape14,tenOneProof14⟩,
  ⟨tenOneShape15,tenOneProof15⟩,
  ⟨tenOneShape16,tenOneProof16⟩,
  ⟨tenOneShape17,tenOneProof17⟩,
  ⟨tenOneShape18,tenOneProof18⟩,
  ⟨tenOneShape19,tenOneProof19⟩,
  ⟨tenOneShape20,tenOneProof20⟩,
  ⟨tenOneShape21,tenOneProof21⟩,
  ⟨tenOneShape22,tenOneProof22⟩,
  ⟨tenOneShape23,tenOneProof23⟩,
  ⟨tenOneShape24,tenOneProof24⟩,
  ⟨tenOneShape25,tenOneProof25⟩,
  ⟨tenOneShape26,tenOneProof26⟩,
  ⟨tenOneShape27,tenOneProof27⟩,
  ⟨tenOneShape28,tenOneProof28⟩,
  ⟨tenOneShape29,tenOneProof29⟩,
  ⟨tenOneShape30,tenOneProof30⟩,
  ⟨tenOneShape31,tenOneProof31⟩,
  ⟨tenOneShape32,tenOneProof32⟩,
  ⟨tenOneShape33,tenOneProof33⟩,
  ⟨tenOneShape34,tenOneProof34⟩,
  ⟨tenOneShape35,tenOneProof35⟩,
  ⟨tenOneShape36,tenOneProof36⟩,
  ⟨tenOneShape37,tenOneProof37⟩,
  ⟨tenOneShape38,tenOneProof38⟩,
  ⟨tenOneShape39,tenOneProof39⟩,
  ⟨tenOneShape40,tenOneProof40⟩,
  ⟨tenOneShape41,tenOneProof41⟩,
  ⟨tenOneShape42,tenOneProof42⟩,
  ⟨tenOneShape43,tenOneProof43⟩,
  ⟨tenOneShape44,tenOneProof44⟩,
  ⟨tenOneShape45,tenOneProof45⟩,
  ⟨tenOneShape46,tenOneProof46⟩,
  ⟨tenOneShape47,tenOneProof47⟩,
  ⟨tenOneShape48,tenOneProof48⟩,
  ⟨tenOneShape49,tenOneProof49⟩,
  ⟨tenOneShape50,tenOneProof50⟩,
  ⟨tenOneShape51,tenOneProof51⟩,
  ⟨tenOneShape52,tenOneProof52⟩,
  ⟨tenOneShape53,tenOneProof53⟩,
  ⟨tenOneShape54,tenOneProof54⟩,
  ⟨tenOneShape55,tenOneProof55⟩,
  ⟨tenOneShape56,tenOneProof56⟩,
  ⟨tenOneShape57,tenOneProof57⟩,
  ⟨tenOneShape58,tenOneProof58⟩,
  ⟨tenOneShape59,tenOneProof59⟩,
  ⟨tenOneShape60,tenOneProof60⟩,
  ⟨tenOneShape61,tenOneProof61⟩,
  ⟨tenOneShape62,tenOneProof62⟩,
  ⟨tenOneShape63,tenOneProof63⟩,
  ⟨tenOneShape64,tenOneProof64⟩,
  ⟨tenOneShape65,tenOneProof65⟩,
  ⟨tenOneShape66,tenOneProof66⟩,
  ⟨tenOneShape67,tenOneProof67⟩,
  ⟨tenOneShape68,tenOneProof68⟩,
  ⟨tenOneShape69,tenOneProof69⟩,
  ⟨tenOneShape70,tenOneProof70⟩,
  ⟨tenOneShape71,tenOneProof71⟩,
  ⟨tenOneShape72,tenOneProof72⟩,
  ⟨tenOneShape73,tenOneProof73⟩,
  ⟨tenOneShape74,tenOneProof74⟩,
  ⟨tenOneShape75,tenOneProof75⟩,
  ⟨tenOneShape76,tenOneProof76⟩,
  ⟨tenOneShape77,tenOneProof77⟩,
  ⟨tenOneShape78,tenOneProof78⟩,
  ⟨tenOneShape79,tenOneProof79⟩,
  ⟨tenOneShape80,tenOneProof80⟩,
  ⟨tenOneShape81,tenOneProof81⟩,
  ⟨tenOneShape82,tenOneProof82⟩,
  ⟨tenOneShape83,tenOneProof83⟩,
  ⟨tenOneShape84,tenOneProof84⟩,
  ⟨tenOneShape85,tenOneProof85⟩,
  ⟨tenOneShape86,tenOneProof86⟩,
  ⟨tenOneShape87,tenOneProof87⟩,
  ⟨tenOneShape88,tenOneProof88⟩,
  ⟨tenOneShape89,tenOneProof89⟩,
  ⟨tenOneShape90,tenOneProof90⟩,
  ⟨tenOneShape91,tenOneProof91⟩,
  ⟨tenOneShape92,tenOneProof92⟩,
  ⟨tenOneShape93,tenOneProof93⟩,
  ⟨tenOneShape94,tenOneProof94⟩,
  ⟨tenOneShape95,tenOneProof95⟩,
  ⟨tenOneShape96,tenOneProof96⟩,
  ⟨tenOneShape97,tenOneProof97⟩,
  ⟨tenOneShape98,tenOneProof98⟩,
  ⟨tenOneShape99,tenOneProof99⟩,
  ⟨tenOneShape100,tenOneProof100⟩,
  ⟨tenOneShape101,tenOneProof101⟩,
  ⟨tenOneShape102,tenOneProof102⟩,
  ⟨tenOneShape103,tenOneProof103⟩,
  ⟨tenOneShape104,tenOneProof104⟩,
  ⟨tenOneShape105,tenOneProof105⟩,
  ⟨tenOneShape106,tenOneProof106⟩,
  ⟨tenOneShape107,tenOneProof107⟩,
  ⟨tenOneShape108,tenOneProof108⟩,
  ⟨tenOneShape109,tenOneProof109⟩,
  ⟨tenOneShape110,tenOneProof110⟩,
  ⟨tenOneShape111,tenOneProof111⟩,
  ⟨tenOneShape112,tenOneProof112⟩,
  ⟨tenOneShape113,tenOneProof113⟩,
  ⟨tenOneShape114,tenOneProof114⟩,
  ⟨tenOneShape115,tenOneProof115⟩,
  ⟨tenOneShape116,tenOneProof116⟩,
  ⟨tenOneShape117,tenOneProof117⟩,
  ⟨tenOneShape118,tenOneProof118⟩,
  ⟨tenOneShape119,tenOneProof119⟩,
  ⟨tenOneShape120,tenOneProof120⟩,
  ⟨tenOneShape121,tenOneProof121⟩,
  ⟨tenOneShape122,tenOneProof122⟩,
  ⟨tenOneShape123,tenOneProof123⟩,
  ⟨tenOneShape124,tenOneProof124⟩,
  ⟨tenOneShape125,tenOneProof125⟩
]

set_option maxRecDepth 35000 in
set_option maxHeartbeats 0 in
theorem tenOneCoatomAtlas_covers : ∀ s∈tenOneCoatomBoards,
    s∈tenOneCoatomCuts ∨ s∈tenOneCoatomAtlas.map TenOneCoatomBoard.s := by decide +kernel

#print axioms tenOneCoatomAtlas_covers
end UnionClosedBoundary.FiniteMask
