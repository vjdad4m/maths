import CardinalityElevenThreePart0
import CardinalityElevenThreePart1
import CardinalityElevenThreePart2
import CardinalityElevenThreePart3
import CardinalityElevenThreePart4
import CardinalityElevenThreePart5
import CardinalityElevenThreePart6
import CardinalityElevenThreePart7
import CardinalityElevenThreePart8
import CardinalityElevenThreePart9
import CardinalityElevenThreePart10
import CardinalityElevenThreePart11
import CardinalityElevenThreePart12
import CardinalityElevenThreePart13
import CardinalityElevenThreePart14
import CardinalityElevenThreePart15
import CardinalityElevenThreePart16
import CardinalityElevenThreePart17
import CardinalityElevenThreePart18
import CardinalityElevenThreePart19
import CardinalityElevenThreePart20
import CardinalityElevenThreePart21
import CardinalityElevenThreePart22
import CardinalityElevenThreePart23
import CardinalityElevenThreePart24
import CardinalityElevenThreePart25
import CardinalityElevenThreeTree0
import CardinalityElevenThreeTree6
import CardinalityElevenThreeTree20
import CardinalityElevenThreeTree26
import CardinalityElevenThreeTree43
import CardinalityElevenThreeTree51
import CardinalityElevenThreeTree57
import CardinalityElevenThreeTree63
import CardinalityElevenThreeTree65
import CardinalityElevenThreeTree69
import CardinalityElevenThreeTree70
import CardinalityElevenThreeTree73
import CardinalityElevenThreeTree74
import CardinalityElevenThreeTree75
import CardinalityElevenThreeTree83
import CardinalityElevenThreeTree95
import CardinalityElevenThreeTree99
import CardinalityElevenThreeTree101
import CardinalityElevenThreeTree102
import CardinalityElevenThreeTree109
import CardinalityElevenThreeTree110
import CardinalityElevenThreeTree111
import CardinalityElevenThreeTree112
import CardinalityElevenThreeTree113
import CardinalityElevenThreeTree126
import CardinalityElevenThreeTree127
import CardinalityElevenThreeTree130
import CardinalityElevenThreeTree131
import CardinalityElevenThreeTree132
import CardinalityElevenThreeTree134
import CardinalityElevenThreeTree135
import CardinalityFiniteTwoUpper
import CardinalityNineOmissionShapeEnumeration
import CardinalityElevenSquareCut

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

structure ElevenThreeCut where
  s : OmissionShape
  c : ℕ
  r : ℕ
  valid : twoUpperCheck 11 s c r
  width : 11-rank 11 c ≤ 10

def elevenThreeCuts : List ElevenThreeCut := []

def elevenThreeChoices : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => (shapeCoatoms 11 s).toFinset.card=3)

def elevenThreeProofs : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenThreeShape0,elevenThreeProof0⟩,
  ⟨elevenThreeShape1,elevenThreeProof1⟩,
  ⟨elevenThreeShape2,elevenThreeProof2⟩,
  ⟨elevenThreeShape3,elevenThreeProof3⟩,
  ⟨elevenThreeShape4,elevenThreeProof4⟩,
  ⟨elevenThreeShape5,elevenThreeProof5⟩,
  ⟨elevenThreeShape6,elevenThreeProof6⟩,
  ⟨elevenThreeShape7,elevenThreeProof7⟩,
  ⟨elevenThreeShape8,elevenThreeProof8⟩,
  ⟨elevenThreeShape9,elevenThreeProof9⟩,
  ⟨elevenThreeShape10,elevenThreeProof10⟩,
  ⟨elevenThreeShape11,elevenThreeProof11⟩,
  ⟨elevenThreeShape12,elevenThreeProof12⟩,
  ⟨elevenThreeShape13,elevenThreeProof13⟩,
  ⟨elevenThreeShape14,elevenThreeProof14⟩,
  ⟨elevenThreeShape15,elevenThreeProof15⟩,
  ⟨elevenThreeShape16,elevenThreeProof16⟩,
  ⟨elevenThreeShape17,elevenThreeProof17⟩,
  ⟨elevenThreeShape18,elevenThreeProof18⟩,
  ⟨elevenThreeShape19,elevenThreeProof19⟩,
  ⟨elevenThreeShape20,elevenThreeProof20⟩,
  ⟨elevenThreeShape21,elevenThreeProof21⟩,
  ⟨elevenThreeShape22,elevenThreeProof22⟩,
  ⟨elevenThreeShape23,elevenThreeProof23⟩,
  ⟨elevenThreeShape24,elevenThreeProof24⟩,
  ⟨elevenThreeShape25,elevenThreeProof25⟩,
  ⟨elevenThreeShape26,elevenThreeProof26⟩,
  ⟨elevenThreeShape27,elevenThreeProof27⟩,
  ⟨elevenThreeShape28,elevenThreeProof28⟩,
  ⟨elevenThreeShape29,elevenThreeProof29⟩,
  ⟨elevenThreeShape30,elevenThreeProof30⟩,
  ⟨elevenThreeShape31,elevenThreeProof31⟩,
  ⟨elevenThreeShape32,elevenThreeProof32⟩,
  ⟨elevenThreeShape33,elevenThreeProof33⟩,
  ⟨elevenThreeShape34,elevenThreeProof34⟩,
  ⟨elevenThreeShape35,elevenThreeProof35⟩,
  ⟨elevenThreeShape36,elevenThreeProof36⟩,
  ⟨elevenThreeShape37,elevenThreeProof37⟩,
  ⟨elevenThreeShape38,elevenThreeProof38⟩,
  ⟨elevenThreeShape39,elevenThreeProof39⟩,
  ⟨elevenThreeShape40,elevenThreeProof40⟩,
  ⟨elevenThreeShape41,elevenThreeProof41⟩,
  ⟨elevenThreeShape42,elevenThreeProof42⟩,
  ⟨elevenThreeShape43,elevenThreeProof43⟩,
  ⟨elevenThreeShape44,elevenThreeProof44⟩,
  ⟨elevenThreeShape45,elevenThreeProof45⟩,
  ⟨elevenThreeShape46,elevenThreeProof46⟩,
  ⟨elevenThreeShape47,elevenThreeProof47⟩,
  ⟨elevenThreeShape48,elevenThreeProof48⟩,
  ⟨elevenThreeShape49,elevenThreeProof49⟩,
  ⟨elevenThreeShape50,elevenThreeProof50⟩,
  ⟨elevenThreeShape51,elevenThreeProof51⟩,
  ⟨elevenThreeShape52,elevenThreeProof52⟩,
  ⟨elevenThreeShape53,elevenThreeProof53⟩,
  ⟨elevenThreeShape54,elevenThreeProof54⟩,
  ⟨elevenThreeShape55,elevenThreeProof55⟩,
  ⟨elevenThreeShape56,elevenThreeProof56⟩,
  ⟨elevenThreeShape57,elevenThreeProof57⟩,
  ⟨elevenThreeShape58,elevenThreeProof58⟩,
  ⟨elevenThreeShape59,elevenThreeProof59⟩,
  ⟨elevenThreeShape60,elevenThreeProof60⟩,
  ⟨elevenThreeShape61,elevenThreeProof61⟩,
  ⟨elevenThreeShape62,elevenThreeProof62⟩,
  ⟨elevenThreeShape63,elevenThreeProof63⟩,
  ⟨elevenThreeShape64,elevenThreeProof64⟩,
  ⟨elevenThreeShape65,elevenThreeProof65⟩,
  ⟨elevenThreeShape66,elevenThreeProof66⟩,
  ⟨elevenThreeShape67,elevenThreeProof67⟩,
  ⟨elevenThreeShape68,elevenThreeProof68⟩,
  ⟨elevenThreeShape69,elevenThreeProof69⟩,
  ⟨elevenThreeShape70,elevenThreeProof70⟩,
  ⟨elevenThreeShape71,elevenThreeProof71⟩,
  ⟨elevenThreeShape72,elevenThreeProof72⟩,
  ⟨elevenThreeShape73,elevenThreeProof73⟩,
  ⟨elevenThreeShape74,elevenThreeProof74⟩,
  ⟨elevenThreeShape75,elevenThreeProof75⟩,
  ⟨elevenThreeShape77,elevenThreeProof77⟩,
  ⟨elevenThreeShape78,elevenThreeProof78⟩,
  ⟨elevenThreeShape79,elevenThreeProof79⟩,
  ⟨elevenThreeShape80,elevenThreeProof80⟩,
  ⟨elevenThreeShape81,elevenThreeProof81⟩,
  ⟨elevenThreeShape82,elevenThreeProof82⟩,
  ⟨elevenThreeShape83,elevenThreeProof83⟩,
  ⟨elevenThreeShape84,elevenThreeProof84⟩,
  ⟨elevenThreeShape85,elevenThreeProof85⟩,
  ⟨elevenThreeShape86,elevenThreeProof86⟩,
  ⟨elevenThreeShape87,elevenThreeProof87⟩,
  ⟨elevenThreeShape88,elevenThreeProof88⟩,
  ⟨elevenThreeShape89,elevenThreeProof89⟩,
  ⟨elevenThreeShape90,elevenThreeProof90⟩,
  ⟨elevenThreeShape91,elevenThreeProof91⟩,
  ⟨elevenThreeShape92,elevenThreeProof92⟩,
  ⟨elevenThreeShape93,elevenThreeProof93⟩,
  ⟨elevenThreeShape94,elevenThreeProof94⟩,
  ⟨elevenThreeShape95,elevenThreeProof95⟩,
  ⟨elevenThreeShape96,elevenThreeProof96⟩,
  ⟨elevenThreeShape97,elevenThreeProof97⟩,
  ⟨elevenThreeShape98,elevenThreeProof98⟩,
  ⟨elevenThreeShape99,elevenThreeProof99⟩,
  ⟨elevenThreeShape100,elevenThreeProof100⟩,
  ⟨elevenThreeShape101,elevenThreeProof101⟩,
  ⟨elevenThreeShape102,elevenThreeProof102⟩,
  ⟨elevenThreeShape103,elevenThreeProof103⟩,
  ⟨elevenThreeShape104,elevenThreeProof104⟩,
  ⟨elevenThreeShape105,elevenThreeProof105⟩,
  ⟨elevenThreeShape106,elevenThreeProof106⟩,
  ⟨elevenThreeShape107,elevenThreeProof107⟩,
  ⟨elevenThreeShape108,elevenThreeProof108⟩,
  ⟨elevenThreeShape109,elevenThreeProof109⟩,
  ⟨elevenThreeShape110,elevenThreeProof110⟩,
  ⟨elevenThreeShape111,elevenThreeProof111⟩,
  ⟨elevenThreeShape112,elevenThreeProof112⟩,
  ⟨elevenThreeShape113,elevenThreeProof113⟩,
  ⟨elevenThreeShape114,elevenThreeProof114⟩,
  ⟨elevenThreeShape115,elevenThreeProof115⟩,
  ⟨elevenThreeShape116,elevenThreeProof116⟩,
  ⟨elevenThreeShape117,elevenThreeProof117⟩,
  ⟨elevenThreeShape118,elevenThreeProof118⟩,
  ⟨elevenThreeShape119,elevenThreeProof119⟩,
  ⟨elevenThreeShape120,elevenThreeProof120⟩,
  ⟨elevenThreeShape121,elevenThreeProof121⟩,
  ⟨elevenThreeShape122,elevenThreeProof122⟩,
  ⟨elevenThreeShape123,elevenThreeProof123⟩,
  ⟨elevenThreeShape124,elevenThreeProof124⟩,
  ⟨elevenThreeShape125,elevenThreeProof125⟩,
  ⟨elevenThreeShape126,elevenThreeProof126⟩,
  ⟨elevenThreeShape127,elevenThreeProof127⟩,
  ⟨elevenThreeShape128,elevenThreeProof128⟩,
  ⟨elevenThreeShape129,elevenThreeProof129⟩,
  ⟨elevenThreeShape130,elevenThreeProof130⟩,
  ⟨elevenThreeShape131,elevenThreeProof131⟩,
  ⟨elevenThreeShape132,elevenThreeProof132⟩,
  ⟨elevenThreeShape133,elevenThreeProof133⟩,
  ⟨elevenThreeShape134,elevenThreeProof134⟩,
  ⟨elevenThreeShape135,elevenThreeProof135⟩
]

theorem elevenThree_cover : ∀ s ∈ elevenThreeChoices, s=elevenSquareShape ∨
    s ∈ elevenThreeCuts.map ElevenThreeCut.s ∨ s ∈ elevenThreeProofs.map Sigma.fst :=
  by decide +kernel

#print axioms elevenThree_cover
end UnionClosedBoundary.FiniteMask
