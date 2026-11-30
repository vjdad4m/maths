import CardinalityElevenNoCoatomPart0
import CardinalityElevenNoCoatomPart1
import CardinalityElevenNoCoatomPart2
import CardinalityElevenNoCoatomPart3
import CardinalityElevenNoCoatomPart4
import CardinalityElevenNoCoatomPart5
import CardinalityElevenNoCoatomPart6
import CardinalityElevenNoCoatomPart7
import CardinalityElevenNoCoatomPart8
import CardinalityElevenNoCoatomPart9
import CardinalityElevenNoCoatomPart10
import CardinalityElevenNoCoatomPart11
import CardinalityElevenNoCoatomPart12
import CardinalityElevenNoCoatomPart13
import CardinalityElevenNoCoatomPart14
import CardinalityElevenNoCoatomPart15
import CardinalityElevenNoCoatomPart16
import CardinalityElevenNoCoatomPart17
import CardinalityElevenNoCoatomPart18
import CardinalityElevenNoCoatomPart19
import CardinalityElevenNoCoatomPart20
import CardinalityElevenNoCoatomPart21
import CardinalityElevenNoCoatomPart22
import CardinalityElevenNoCoatomPart23
import CardinalityElevenNoCoatomPart24
import CardinalityElevenNoCoatomPart25
import CardinalityElevenNoCoatomPart26
import CardinalityElevenNoCoatomPart27
import CardinalityElevenNoCoatomPart28
import CardinalityElevenNoCoatomPart29
import CardinalityElevenNoCoatomPart30
import CardinalityElevenNoCoatomPart31
import CardinalityNineOmissionShapeEnumeration
import CardinalityFiniteSingleCore
import CardinalityNineComplete

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

structure ElevenNoCoatomBoard where
  s : OmissionShape
  proof : LPProof 11 s [2047] []

def elevenNoCoatomBoards : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => s.all (fun p => p.1 != 1))

def elevenSingleCoreBoards : List OmissionShape := (List.range 10).map fun k => [(k+2,9-k)]

def elevenNoCoatomAtlas : List ElevenNoCoatomBoard := [
  ⟨elevenShape0,elevenProof0⟩,
  ⟨elevenShape1,elevenProof1⟩,
  ⟨elevenShape2,elevenProof2⟩,
  ⟨elevenShape3,elevenProof3⟩,
  ⟨elevenShape4,elevenProof4⟩,
  ⟨elevenShape5,elevenProof5⟩,
  ⟨elevenShape6,elevenProof6⟩,
  ⟨elevenShape7,elevenProof7⟩,
  ⟨elevenShape8,elevenProof8⟩,
  ⟨elevenShape9,elevenProof9⟩,
  ⟨elevenShape10,elevenProof10⟩,
  ⟨elevenShape11,elevenProof11⟩,
  ⟨elevenShape12,elevenProof12⟩,
  ⟨elevenShape13,elevenProof13⟩,
  ⟨elevenShape14,elevenProof14⟩,
  ⟨elevenShape15,elevenProof15⟩,
  ⟨elevenShape16,elevenProof16⟩,
  ⟨elevenShape17,elevenProof17⟩,
  ⟨elevenShape18,elevenProof18⟩,
  ⟨elevenShape19,elevenProof19⟩,
  ⟨elevenShape20,elevenProof20⟩,
  ⟨elevenShape21,elevenProof21⟩,
  ⟨elevenShape22,elevenProof22⟩,
  ⟨elevenShape23,elevenProof23⟩,
  ⟨elevenShape24,elevenProof24⟩,
  ⟨elevenShape25,elevenProof25⟩,
  ⟨elevenShape26,elevenProof26⟩,
  ⟨elevenShape27,elevenProof27⟩,
  ⟨elevenShape28,elevenProof28⟩,
  ⟨elevenShape29,elevenProof29⟩,
  ⟨elevenShape30,elevenProof30⟩,
  ⟨elevenShape31,elevenProof31⟩,
  ⟨elevenShape32,elevenProof32⟩,
  ⟨elevenShape33,elevenProof33⟩,
  ⟨elevenShape34,elevenProof34⟩,
  ⟨elevenShape35,elevenProof35⟩,
  ⟨elevenShape36,elevenProof36⟩,
  ⟨elevenShape37,elevenProof37⟩,
  ⟨elevenShape38,elevenProof38⟩,
  ⟨elevenShape39,elevenProof39⟩,
  ⟨elevenShape40,elevenProof40⟩,
  ⟨elevenShape41,elevenProof41⟩,
  ⟨elevenShape42,elevenProof42⟩,
  ⟨elevenShape43,elevenProof43⟩,
  ⟨elevenShape44,elevenProof44⟩,
  ⟨elevenShape45,elevenProof45⟩,
  ⟨elevenShape46,elevenProof46⟩,
  ⟨elevenShape47,elevenProof47⟩,
  ⟨elevenShape48,elevenProof48⟩,
  ⟨elevenShape49,elevenProof49⟩,
  ⟨elevenShape50,elevenProof50⟩,
  ⟨elevenShape51,elevenProof51⟩,
  ⟨elevenShape52,elevenProof52⟩,
  ⟨elevenShape53,elevenProof53⟩,
  ⟨elevenShape54,elevenProof54⟩,
  ⟨elevenShape55,elevenProof55⟩,
  ⟨elevenShape56,elevenProof56⟩,
  ⟨elevenShape57,elevenProof57⟩,
  ⟨elevenShape58,elevenProof58⟩,
  ⟨elevenShape59,elevenProof59⟩,
  ⟨elevenShape60,elevenProof60⟩,
  ⟨elevenShape61,elevenProof61⟩,
  ⟨elevenShape62,elevenProof62⟩,
  ⟨elevenShape63,elevenProof63⟩,
  ⟨elevenShape64,elevenProof64⟩,
  ⟨elevenShape65,elevenProof65⟩,
  ⟨elevenShape66,elevenProof66⟩,
  ⟨elevenShape67,elevenProof67⟩,
  ⟨elevenShape68,elevenProof68⟩,
  ⟨elevenShape69,elevenProof69⟩,
  ⟨elevenShape70,elevenProof70⟩,
  ⟨elevenShape71,elevenProof71⟩,
  ⟨elevenShape72,elevenProof72⟩,
  ⟨elevenShape73,elevenProof73⟩,
  ⟨elevenShape74,elevenProof74⟩,
  ⟨elevenShape75,elevenProof75⟩,
  ⟨elevenShape76,elevenProof76⟩,
  ⟨elevenShape77,elevenProof77⟩,
  ⟨elevenShape78,elevenProof78⟩,
  ⟨elevenShape79,elevenProof79⟩,
  ⟨elevenShape80,elevenProof80⟩,
  ⟨elevenShape81,elevenProof81⟩,
  ⟨elevenShape82,elevenProof82⟩,
  ⟨elevenShape83,elevenProof83⟩,
  ⟨elevenShape84,elevenProof84⟩,
  ⟨elevenShape85,elevenProof85⟩,
  ⟨elevenShape86,elevenProof86⟩,
  ⟨elevenShape87,elevenProof87⟩,
  ⟨elevenShape88,elevenProof88⟩,
  ⟨elevenShape89,elevenProof89⟩,
  ⟨elevenShape90,elevenProof90⟩,
  ⟨elevenShape91,elevenProof91⟩,
  ⟨elevenShape92,elevenProof92⟩,
  ⟨elevenShape93,elevenProof93⟩,
  ⟨elevenShape94,elevenProof94⟩,
  ⟨elevenShape95,elevenProof95⟩,
  ⟨elevenShape96,elevenProof96⟩,
  ⟨elevenShape97,elevenProof97⟩,
  ⟨elevenShape98,elevenProof98⟩,
  ⟨elevenShape99,elevenProof99⟩,
  ⟨elevenShape100,elevenProof100⟩,
  ⟨elevenShape101,elevenProof101⟩,
  ⟨elevenShape102,elevenProof102⟩,
  ⟨elevenShape103,elevenProof103⟩,
  ⟨elevenShape104,elevenProof104⟩,
  ⟨elevenShape105,elevenProof105⟩,
  ⟨elevenShape106,elevenProof106⟩,
  ⟨elevenShape107,elevenProof107⟩,
  ⟨elevenShape108,elevenProof108⟩,
  ⟨elevenShape109,elevenProof109⟩,
  ⟨elevenShape110,elevenProof110⟩,
  ⟨elevenShape111,elevenProof111⟩,
  ⟨elevenShape112,elevenProof112⟩,
  ⟨elevenShape113,elevenProof113⟩,
  ⟨elevenShape114,elevenProof114⟩,
  ⟨elevenShape115,elevenProof115⟩,
  ⟨elevenShape116,elevenProof116⟩,
  ⟨elevenShape117,elevenProof117⟩,
  ⟨elevenShape118,elevenProof118⟩,
  ⟨elevenShape119,elevenProof119⟩,
  ⟨elevenShape120,elevenProof120⟩,
  ⟨elevenShape121,elevenProof121⟩,
  ⟨elevenShape122,elevenProof122⟩,
  ⟨elevenShape123,elevenProof123⟩,
  ⟨elevenShape124,elevenProof124⟩,
  ⟨elevenShape125,elevenProof125⟩,
  ⟨elevenShape126,elevenProof126⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem elevenNoCoatomAtlas_covers : ∀ s∈elevenNoCoatomBoards,
    s = [(2,0),(2,7)] ∨ s ∈ elevenSingleCoreBoards ∨
      s∈elevenNoCoatomAtlas.map ElevenNoCoatomBoard.s := by decide +kernel

#print axioms elevenNoCoatomAtlas_covers
end UnionClosedBoundary.FiniteMask
