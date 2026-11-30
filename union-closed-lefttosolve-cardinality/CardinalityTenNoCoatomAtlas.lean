import CardinalityTenNoCoatomPart0
import CardinalityTenNoCoatomPart1
import CardinalityTenNoCoatomPart2
import CardinalityTenNoCoatomPart3
import CardinalityTenNoCoatomPart4
import CardinalityTenNoCoatomPart5
import CardinalityTenNoCoatomPart6
import CardinalityTenNoCoatomPart7
import CardinalityTenNoCoatomPart8
import CardinalityTenNoCoatomPart9
import CardinalityTenNoCoatomPart10
import CardinalityTenNoCoatomPart11
import CardinalityTenNoCoatomPart12
import CardinalityTenNoCoatomPart13
import CardinalityTenNoCoatomPart14
import CardinalityTenNoCoatomPart15
import CardinalityTenNoCoatomPart16
import CardinalityTenNoCoatomPart17
import CardinalityTenNoCoatomPart18
import CardinalityTenNoCoatomPart19
import CardinalityTenNoCoatomPart20
import CardinalityTenNoCoatomPart21
import CardinalityNineOmissionShapeEnumeration
import CardinalityTenSingleCore

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)

structure TenNoCoatomBoard where
  s : OmissionShape
  proof : LPProof 10 s [1023] []

def tenNoCoatomAtlas : List TenNoCoatomBoard := [
  ⟨tenShape0,tenProof0⟩,
  ⟨tenShape1,tenProof1⟩,
  ⟨tenShape2,tenProof2⟩,
  ⟨tenShape3,tenProof3⟩,
  ⟨tenShape4,tenProof4⟩,
  ⟨tenShape5,tenProof5⟩,
  ⟨tenShape6,tenProof6⟩,
  ⟨tenShape7,tenProof7⟩,
  ⟨tenShape8,tenProof8⟩,
  ⟨tenShape9,tenProof9⟩,
  ⟨tenShape10,tenProof10⟩,
  ⟨tenShape11,tenProof11⟩,
  ⟨tenShape12,tenProof12⟩,
  ⟨tenShape13,tenProof13⟩,
  ⟨tenShape14,tenProof14⟩,
  ⟨tenShape15,tenProof15⟩,
  ⟨tenShape16,tenProof16⟩,
  ⟨tenShape17,tenProof17⟩,
  ⟨tenShape18,tenProof18⟩,
  ⟨tenShape19,tenProof19⟩,
  ⟨tenShape20,tenProof20⟩,
  ⟨tenShape21,tenProof21⟩,
  ⟨tenShape22,tenProof22⟩,
  ⟨tenShape23,tenProof23⟩,
  ⟨tenShape24,tenProof24⟩,
  ⟨tenShape25,tenProof25⟩,
  ⟨tenShape26,tenProof26⟩,
  ⟨tenShape27,tenProof27⟩,
  ⟨tenShape28,tenProof28⟩,
  ⟨tenShape29,tenProof29⟩,
  ⟨tenShape30,tenProof30⟩,
  ⟨tenShape31,tenProof31⟩,
  ⟨tenShape32,tenProof32⟩,
  ⟨tenShape33,tenProof33⟩,
  ⟨tenShape34,tenProof34⟩,
  ⟨tenShape35,tenProof35⟩,
  ⟨tenShape36,tenProof36⟩,
  ⟨tenShape37,tenProof37⟩,
  ⟨tenShape38,tenProof38⟩,
  ⟨tenShape39,tenProof39⟩,
  ⟨tenShape40,tenProof40⟩,
  ⟨tenShape41,tenProof41⟩,
  ⟨tenShape42,tenProof42⟩,
  ⟨tenShape43,tenProof43⟩,
  ⟨tenShape44,tenProof44⟩,
  ⟨tenShape45,tenProof45⟩,
  ⟨tenShape46,tenProof46⟩,
  ⟨tenShape47,tenProof47⟩,
  ⟨tenShape48,tenProof48⟩,
  ⟨tenShape49,tenProof49⟩,
  ⟨tenShape50,tenProof50⟩,
  ⟨tenShape51,tenProof51⟩,
  ⟨tenShape52,tenProof52⟩,
  ⟨tenShape53,tenProof53⟩,
  ⟨tenShape54,tenProof54⟩,
  ⟨tenShape55,tenProof55⟩,
  ⟨tenShape56,tenProof56⟩,
  ⟨tenShape57,tenProof57⟩,
  ⟨tenShape58,tenProof58⟩,
  ⟨tenShape59,tenProof59⟩,
  ⟨tenShape60,tenProof60⟩,
  ⟨tenShape61,tenProof61⟩,
  ⟨tenShape62,tenProof62⟩,
  ⟨tenShape63,tenProof63⟩,
  ⟨tenShape64,tenProof64⟩,
  ⟨tenShape65,tenProof65⟩,
  ⟨tenShape66,tenProof66⟩,
  ⟨tenShape67,tenProof67⟩,
  ⟨tenShape68,tenProof68⟩,
  ⟨tenShape69,tenProof69⟩,
  ⟨tenShape70,tenProof70⟩,
  ⟨tenShape71,tenProof71⟩,
  ⟨tenShape72,tenProof72⟩,
  ⟨tenShape73,tenProof73⟩,
  ⟨tenShape74,tenProof74⟩,
  ⟨tenShape75,tenProof75⟩,
  ⟨tenShape76,tenProof76⟩,
  ⟨tenShape77,tenProof77⟩,
  ⟨tenShape78,tenProof78⟩,
  ⟨tenShape79,tenProof79⟩,
  ⟨tenShape80,tenProof80⟩,
  ⟨tenShape81,tenProof81⟩,
  ⟨tenShape82,tenProof82⟩,
  ⟨tenShape83,tenProof83⟩,
  ⟨tenShape84,tenProof84⟩,
  ⟨tenShape85,tenProof85⟩,
  ⟨tenShape86,tenProof86⟩
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tenNoCoatomAtlas_covers : ∀ s ∈ omissionShapeChoices 10 10 20,
    s = [(2,8)] ∨ s ∈ tenNoCoatomAtlas.map TenNoCoatomBoard.s := by decide +kernel

#print axioms tenNoCoatomAtlas_covers
end UnionClosedBoundary.FiniteMask
