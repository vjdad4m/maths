import CardinalityElevenFourPart0
import CardinalityElevenFourPart1
import CardinalityElevenFourPart2
import CardinalityElevenFourPart3
import CardinalityElevenFourPart4
import CardinalityElevenFourPart5
import CardinalityElevenFourPart6
import CardinalityElevenFourPart7
import CardinalityElevenFourPart8
import CardinalityElevenFourPart9
import CardinalityElevenFourPart10
import CardinalityElevenFourPart11
import CardinalityElevenFourPart12
import CardinalityElevenFourPart13
import CardinalityElevenFourPart14
import CardinalityElevenFourTree0
import CardinalityElevenFourTree2
import CardinalityElevenFourTree10
import CardinalityElevenFourTree13
import CardinalityElevenFourTree18
import CardinalityElevenFourTree24
import CardinalityElevenFourTree32
import CardinalityElevenFourTree36
import CardinalityElevenFourTree37
import CardinalityElevenFourTree40
import CardinalityElevenFourTree41
import CardinalityElevenFourTree42
import CardinalityElevenFourTree56
import CardinalityElevenFourTree57
import CardinalityElevenFourTree60
import CardinalityElevenFourTree61
import CardinalityElevenFourTree62
import CardinalityElevenFourTree69
import CardinalityElevenFourTree70
import CardinalityElevenFourTree72
import CardinalityElevenFourTree73
import CardinalityElevenFourTree74
import CardinalityElevenFourTree78
import CardinalityFiniteTwoUpper
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

structure ElevenFourCut where
  s : OmissionShape
  c : ℕ
  r : ℕ
  valid : twoUpperCheck 11 s c r
  width : 11-rank 11 c ≤ 10

def elevenFourCuts : List ElevenFourCut := []

def elevenFourChoices : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => (shapeCoatoms 11 s).toFinset.card=4)

def elevenFourProofs : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenFourShape0,elevenFourProof0⟩,
  ⟨elevenFourShape1,elevenFourProof1⟩,
  ⟨elevenFourShape2,elevenFourProof2⟩,
  ⟨elevenFourShape3,elevenFourProof3⟩,
  ⟨elevenFourShape4,elevenFourProof4⟩,
  ⟨elevenFourShape5,elevenFourProof5⟩,
  ⟨elevenFourShape6,elevenFourProof6⟩,
  ⟨elevenFourShape7,elevenFourProof7⟩,
  ⟨elevenFourShape8,elevenFourProof8⟩,
  ⟨elevenFourShape9,elevenFourProof9⟩,
  ⟨elevenFourShape10,elevenFourProof10⟩,
  ⟨elevenFourShape11,elevenFourProof11⟩,
  ⟨elevenFourShape12,elevenFourProof12⟩,
  ⟨elevenFourShape13,elevenFourProof13⟩,
  ⟨elevenFourShape14,elevenFourProof14⟩,
  ⟨elevenFourShape15,elevenFourProof15⟩,
  ⟨elevenFourShape16,elevenFourProof16⟩,
  ⟨elevenFourShape17,elevenFourProof17⟩,
  ⟨elevenFourShape18,elevenFourProof18⟩,
  ⟨elevenFourShape19,elevenFourProof19⟩,
  ⟨elevenFourShape20,elevenFourProof20⟩,
  ⟨elevenFourShape21,elevenFourProof21⟩,
  ⟨elevenFourShape22,elevenFourProof22⟩,
  ⟨elevenFourShape23,elevenFourProof23⟩,
  ⟨elevenFourShape24,elevenFourProof24⟩,
  ⟨elevenFourShape25,elevenFourProof25⟩,
  ⟨elevenFourShape26,elevenFourProof26⟩,
  ⟨elevenFourShape27,elevenFourProof27⟩,
  ⟨elevenFourShape28,elevenFourProof28⟩,
  ⟨elevenFourShape29,elevenFourProof29⟩,
  ⟨elevenFourShape30,elevenFourProof30⟩,
  ⟨elevenFourShape31,elevenFourProof31⟩,
  ⟨elevenFourShape32,elevenFourProof32⟩,
  ⟨elevenFourShape33,elevenFourProof33⟩,
  ⟨elevenFourShape34,elevenFourProof34⟩,
  ⟨elevenFourShape35,elevenFourProof35⟩,
  ⟨elevenFourShape36,elevenFourProof36⟩,
  ⟨elevenFourShape37,elevenFourProof37⟩,
  ⟨elevenFourShape38,elevenFourProof38⟩,
  ⟨elevenFourShape39,elevenFourProof39⟩,
  ⟨elevenFourShape40,elevenFourProof40⟩,
  ⟨elevenFourShape41,elevenFourProof41⟩,
  ⟨elevenFourShape42,elevenFourProof42⟩,
  ⟨elevenFourShape44,elevenFourProof44⟩,
  ⟨elevenFourShape45,elevenFourProof45⟩,
  ⟨elevenFourShape46,elevenFourProof46⟩,
  ⟨elevenFourShape47,elevenFourProof47⟩,
  ⟨elevenFourShape48,elevenFourProof48⟩,
  ⟨elevenFourShape49,elevenFourProof49⟩,
  ⟨elevenFourShape50,elevenFourProof50⟩,
  ⟨elevenFourShape51,elevenFourProof51⟩,
  ⟨elevenFourShape52,elevenFourProof52⟩,
  ⟨elevenFourShape53,elevenFourProof53⟩,
  ⟨elevenFourShape54,elevenFourProof54⟩,
  ⟨elevenFourShape55,elevenFourProof55⟩,
  ⟨elevenFourShape56,elevenFourProof56⟩,
  ⟨elevenFourShape57,elevenFourProof57⟩,
  ⟨elevenFourShape58,elevenFourProof58⟩,
  ⟨elevenFourShape59,elevenFourProof59⟩,
  ⟨elevenFourShape60,elevenFourProof60⟩,
  ⟨elevenFourShape61,elevenFourProof61⟩,
  ⟨elevenFourShape62,elevenFourProof62⟩,
  ⟨elevenFourShape63,elevenFourProof63⟩,
  ⟨elevenFourShape64,elevenFourProof64⟩,
  ⟨elevenFourShape65,elevenFourProof65⟩,
  ⟨elevenFourShape66,elevenFourProof66⟩,
  ⟨elevenFourShape67,elevenFourProof67⟩,
  ⟨elevenFourShape68,elevenFourProof68⟩,
  ⟨elevenFourShape69,elevenFourProof69⟩,
  ⟨elevenFourShape70,elevenFourProof70⟩,
  ⟨elevenFourShape71,elevenFourProof71⟩,
  ⟨elevenFourShape72,elevenFourProof72⟩,
  ⟨elevenFourShape73,elevenFourProof73⟩,
  ⟨elevenFourShape74,elevenFourProof74⟩,
  ⟨elevenFourShape75,elevenFourProof75⟩,
  ⟨elevenFourShape76,elevenFourProof76⟩,
  ⟨elevenFourShape77,elevenFourProof77⟩,
  ⟨elevenFourShape78,elevenFourProof78⟩,
  ⟨elevenFourShape79,elevenFourProof79⟩,
  ⟨elevenFourShape80,elevenFourProof80⟩
]

theorem elevenFour_cover : ∀ s ∈ elevenFourChoices, s=[(1,0),(1,0),(1,0),(1,7)] ∨
    s ∈ elevenFourCuts.map ElevenFourCut.s ∨ s ∈ elevenFourProofs.map Sigma.fst :=
  by decide +kernel

#print axioms elevenFour_cover
end UnionClosedBoundary.FiniteMask
