import CardinalityElevenOnePart0
import CardinalityElevenOnePart1
import CardinalityElevenOnePart2
import CardinalityElevenOnePart3
import CardinalityElevenOnePart4
import CardinalityElevenOnePart5
import CardinalityElevenOnePart6
import CardinalityElevenOnePart7
import CardinalityElevenOnePart8
import CardinalityElevenOnePart9
import CardinalityElevenOnePart10
import CardinalityElevenOnePart11
import CardinalityElevenOnePart12
import CardinalityElevenOnePart13
import CardinalityElevenOnePart14
import CardinalityElevenOnePart15
import CardinalityElevenOnePart16
import CardinalityElevenOnePart17
import CardinalityElevenOnePart18
import CardinalityElevenOnePart19
import CardinalityElevenOnePart20
import CardinalityElevenOnePart21
import CardinalityElevenOnePart22
import CardinalityElevenOnePart23
import CardinalityElevenOnePart24
import CardinalityElevenOnePart25
import CardinalityElevenOnePart26
import CardinalityElevenOnePart27
import CardinalityElevenOnePart28
import CardinalityElevenOnePart29
import CardinalityElevenOnePart30
import CardinalityElevenOnePart31
import CardinalityElevenOnePart32
import CardinalityElevenOnePart33
import CardinalityElevenOnePart34
import CardinalityElevenOnePart35
import CardinalityElevenOnePart36
import CardinalityElevenOnePart37
import CardinalityElevenOnePart38
import CardinalityElevenOnePart39
import CardinalityElevenOnePart40
import CardinalityElevenOnePart41
import CardinalityElevenOnePart42
import CardinalityElevenOnePart43
import CardinalityElevenOneTree6
import CardinalityElevenOneTree20
import CardinalityElevenOneTree26
import CardinalityElevenOneTree37
import CardinalityElevenOneTree45
import CardinalityElevenOneTree57
import CardinalityElevenOneTree98
import CardinalityElevenOneTree121
import CardinalityElevenOneTree131
import CardinalityElevenOneTree146
import CardinalityElevenOneTree160
import CardinalityElevenOneTree175
import CardinalityElevenOneTree183
import CardinalityElevenOneTree191
import CardinalityElevenOneTree192
import CardinalityElevenOneTree197
import CardinalityElevenOneTree203
import CardinalityElevenOneTree204
import CardinalityElevenOneTree205
import CardinalityElevenOneTree209
import CardinalityElevenOneTree210
import CardinalityElevenOneTree211
import CardinalityElevenOneTree213
import CardinalityFiniteTwoUpper
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

structure ElevenOneCut where
  s : OmissionShape
  c : ℕ
  r : ℕ
  valid : twoUpperCheck 11 s c r
  width : 11-rank 11 c ≤ 10

def elevenOneCut58 : ElevenOneCut := ⟨[(1,0), (2,8)], 6, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut74 : ElevenOneCut := ⟨[(1,0), (3,7)], 14, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut80 : ElevenOneCut := ⟨[(1,0), (4,6)], 30, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut82 : ElevenOneCut := ⟨[(1,0), (5,5)], 62, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut83 : ElevenOneCut := ⟨[(1,0), (6,4)], 126, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut84 : ElevenOneCut := ⟨[(1,0), (7,3)], 254, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut85 : ElevenOneCut := ⟨[(1,0), (8,2)], 510, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut86 : ElevenOneCut := ⟨[(1,0), (9,1)], 1022, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut87 : ElevenOneCut := ⟨[(1,0), (10,0)], 1, 1,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut139 : ElevenOneCut := ⟨[(1,1), (9,0)], 1, 3,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut172 : ElevenOneCut := ⟨[(1,2), (8,0)], 1, 7,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut190 : ElevenOneCut := ⟨[(1,3), (7,0)], 1, 15,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut202 : ElevenOneCut := ⟨[(1,4), (6,0)], 1, 31,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut208 : ElevenOneCut := ⟨[(1,5), (5,0)], 1, 63,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut212 : ElevenOneCut := ⟨[(1,6), (4,0)], 1, 127,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut214 : ElevenOneCut := ⟨[(1,7), (3,0)], 1, 255,
  by decide +kernel, by decide +kernel⟩

def elevenOneCut215 : ElevenOneCut := ⟨[(1,8), (2,0)], 1, 511,
  by decide +kernel, by decide +kernel⟩

def elevenOneCuts : List ElevenOneCut := [elevenOneCut58, elevenOneCut74, elevenOneCut80, elevenOneCut82, elevenOneCut83, elevenOneCut84, elevenOneCut85, elevenOneCut86, elevenOneCut87, elevenOneCut139, elevenOneCut172, elevenOneCut190, elevenOneCut202, elevenOneCut208, elevenOneCut212, elevenOneCut214, elevenOneCut215]

def elevenOneChoices : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => (shapeCoatoms 11 s).toFinset.card=1)

def elevenOneProofs : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenOneShape0,elevenOneProof0⟩,
  ⟨elevenOneShape1,elevenOneProof1⟩,
  ⟨elevenOneShape2,elevenOneProof2⟩,
  ⟨elevenOneShape3,elevenOneProof3⟩,
  ⟨elevenOneShape4,elevenOneProof4⟩,
  ⟨elevenOneShape5,elevenOneProof5⟩,
  ⟨elevenOneShape6,elevenOneProof6⟩,
  ⟨elevenOneShape7,elevenOneProof7⟩,
  ⟨elevenOneShape8,elevenOneProof8⟩,
  ⟨elevenOneShape9,elevenOneProof9⟩,
  ⟨elevenOneShape10,elevenOneProof10⟩,
  ⟨elevenOneShape11,elevenOneProof11⟩,
  ⟨elevenOneShape12,elevenOneProof12⟩,
  ⟨elevenOneShape13,elevenOneProof13⟩,
  ⟨elevenOneShape14,elevenOneProof14⟩,
  ⟨elevenOneShape15,elevenOneProof15⟩,
  ⟨elevenOneShape16,elevenOneProof16⟩,
  ⟨elevenOneShape17,elevenOneProof17⟩,
  ⟨elevenOneShape18,elevenOneProof18⟩,
  ⟨elevenOneShape19,elevenOneProof19⟩,
  ⟨elevenOneShape20,elevenOneProof20⟩,
  ⟨elevenOneShape21,elevenOneProof21⟩,
  ⟨elevenOneShape22,elevenOneProof22⟩,
  ⟨elevenOneShape23,elevenOneProof23⟩,
  ⟨elevenOneShape24,elevenOneProof24⟩,
  ⟨elevenOneShape25,elevenOneProof25⟩,
  ⟨elevenOneShape26,elevenOneProof26⟩,
  ⟨elevenOneShape27,elevenOneProof27⟩,
  ⟨elevenOneShape28,elevenOneProof28⟩,
  ⟨elevenOneShape29,elevenOneProof29⟩,
  ⟨elevenOneShape30,elevenOneProof30⟩,
  ⟨elevenOneShape31,elevenOneProof31⟩,
  ⟨elevenOneShape32,elevenOneProof32⟩,
  ⟨elevenOneShape33,elevenOneProof33⟩,
  ⟨elevenOneShape34,elevenOneProof34⟩,
  ⟨elevenOneShape35,elevenOneProof35⟩,
  ⟨elevenOneShape36,elevenOneProof36⟩,
  ⟨elevenOneShape37,elevenOneProof37⟩,
  ⟨elevenOneShape38,elevenOneProof38⟩,
  ⟨elevenOneShape39,elevenOneProof39⟩,
  ⟨elevenOneShape40,elevenOneProof40⟩,
  ⟨elevenOneShape41,elevenOneProof41⟩,
  ⟨elevenOneShape42,elevenOneProof42⟩,
  ⟨elevenOneShape43,elevenOneProof43⟩,
  ⟨elevenOneShape44,elevenOneProof44⟩,
  ⟨elevenOneShape45,elevenOneProof45⟩,
  ⟨elevenOneShape46,elevenOneProof46⟩,
  ⟨elevenOneShape47,elevenOneProof47⟩,
  ⟨elevenOneShape48,elevenOneProof48⟩,
  ⟨elevenOneShape49,elevenOneProof49⟩,
  ⟨elevenOneShape50,elevenOneProof50⟩,
  ⟨elevenOneShape51,elevenOneProof51⟩,
  ⟨elevenOneShape52,elevenOneProof52⟩,
  ⟨elevenOneShape53,elevenOneProof53⟩,
  ⟨elevenOneShape54,elevenOneProof54⟩,
  ⟨elevenOneShape55,elevenOneProof55⟩,
  ⟨elevenOneShape56,elevenOneProof56⟩,
  ⟨elevenOneShape57,elevenOneProof57⟩,
  ⟨elevenOneShape59,elevenOneProof59⟩,
  ⟨elevenOneShape60,elevenOneProof60⟩,
  ⟨elevenOneShape61,elevenOneProof61⟩,
  ⟨elevenOneShape62,elevenOneProof62⟩,
  ⟨elevenOneShape63,elevenOneProof63⟩,
  ⟨elevenOneShape64,elevenOneProof64⟩,
  ⟨elevenOneShape65,elevenOneProof65⟩,
  ⟨elevenOneShape66,elevenOneProof66⟩,
  ⟨elevenOneShape67,elevenOneProof67⟩,
  ⟨elevenOneShape68,elevenOneProof68⟩,
  ⟨elevenOneShape69,elevenOneProof69⟩,
  ⟨elevenOneShape70,elevenOneProof70⟩,
  ⟨elevenOneShape71,elevenOneProof71⟩,
  ⟨elevenOneShape72,elevenOneProof72⟩,
  ⟨elevenOneShape73,elevenOneProof73⟩,
  ⟨elevenOneShape75,elevenOneProof75⟩,
  ⟨elevenOneShape76,elevenOneProof76⟩,
  ⟨elevenOneShape77,elevenOneProof77⟩,
  ⟨elevenOneShape78,elevenOneProof78⟩,
  ⟨elevenOneShape79,elevenOneProof79⟩,
  ⟨elevenOneShape81,elevenOneProof81⟩,
  ⟨elevenOneShape88,elevenOneProof88⟩,
  ⟨elevenOneShape89,elevenOneProof89⟩,
  ⟨elevenOneShape90,elevenOneProof90⟩,
  ⟨elevenOneShape91,elevenOneProof91⟩,
  ⟨elevenOneShape92,elevenOneProof92⟩,
  ⟨elevenOneShape93,elevenOneProof93⟩,
  ⟨elevenOneShape94,elevenOneProof94⟩,
  ⟨elevenOneShape95,elevenOneProof95⟩,
  ⟨elevenOneShape96,elevenOneProof96⟩,
  ⟨elevenOneShape97,elevenOneProof97⟩,
  ⟨elevenOneShape98,elevenOneProof98⟩,
  ⟨elevenOneShape99,elevenOneProof99⟩,
  ⟨elevenOneShape100,elevenOneProof100⟩,
  ⟨elevenOneShape101,elevenOneProof101⟩,
  ⟨elevenOneShape102,elevenOneProof102⟩,
  ⟨elevenOneShape103,elevenOneProof103⟩,
  ⟨elevenOneShape104,elevenOneProof104⟩,
  ⟨elevenOneShape105,elevenOneProof105⟩,
  ⟨elevenOneShape106,elevenOneProof106⟩,
  ⟨elevenOneShape107,elevenOneProof107⟩,
  ⟨elevenOneShape108,elevenOneProof108⟩,
  ⟨elevenOneShape109,elevenOneProof109⟩,
  ⟨elevenOneShape110,elevenOneProof110⟩,
  ⟨elevenOneShape111,elevenOneProof111⟩,
  ⟨elevenOneShape112,elevenOneProof112⟩,
  ⟨elevenOneShape113,elevenOneProof113⟩,
  ⟨elevenOneShape114,elevenOneProof114⟩,
  ⟨elevenOneShape115,elevenOneProof115⟩,
  ⟨elevenOneShape116,elevenOneProof116⟩,
  ⟨elevenOneShape117,elevenOneProof117⟩,
  ⟨elevenOneShape118,elevenOneProof118⟩,
  ⟨elevenOneShape119,elevenOneProof119⟩,
  ⟨elevenOneShape120,elevenOneProof120⟩,
  ⟨elevenOneShape121,elevenOneProof121⟩,
  ⟨elevenOneShape122,elevenOneProof122⟩,
  ⟨elevenOneShape123,elevenOneProof123⟩,
  ⟨elevenOneShape124,elevenOneProof124⟩,
  ⟨elevenOneShape125,elevenOneProof125⟩,
  ⟨elevenOneShape126,elevenOneProof126⟩,
  ⟨elevenOneShape127,elevenOneProof127⟩,
  ⟨elevenOneShape128,elevenOneProof128⟩,
  ⟨elevenOneShape129,elevenOneProof129⟩,
  ⟨elevenOneShape130,elevenOneProof130⟩,
  ⟨elevenOneShape131,elevenOneProof131⟩,
  ⟨elevenOneShape132,elevenOneProof132⟩,
  ⟨elevenOneShape133,elevenOneProof133⟩,
  ⟨elevenOneShape134,elevenOneProof134⟩,
  ⟨elevenOneShape135,elevenOneProof135⟩,
  ⟨elevenOneShape136,elevenOneProof136⟩,
  ⟨elevenOneShape137,elevenOneProof137⟩,
  ⟨elevenOneShape138,elevenOneProof138⟩,
  ⟨elevenOneShape140,elevenOneProof140⟩,
  ⟨elevenOneShape141,elevenOneProof141⟩,
  ⟨elevenOneShape142,elevenOneProof142⟩,
  ⟨elevenOneShape143,elevenOneProof143⟩,
  ⟨elevenOneShape144,elevenOneProof144⟩,
  ⟨elevenOneShape145,elevenOneProof145⟩,
  ⟨elevenOneShape146,elevenOneProof146⟩,
  ⟨elevenOneShape147,elevenOneProof147⟩,
  ⟨elevenOneShape148,elevenOneProof148⟩,
  ⟨elevenOneShape149,elevenOneProof149⟩,
  ⟨elevenOneShape150,elevenOneProof150⟩,
  ⟨elevenOneShape151,elevenOneProof151⟩,
  ⟨elevenOneShape152,elevenOneProof152⟩,
  ⟨elevenOneShape153,elevenOneProof153⟩,
  ⟨elevenOneShape154,elevenOneProof154⟩,
  ⟨elevenOneShape155,elevenOneProof155⟩,
  ⟨elevenOneShape156,elevenOneProof156⟩,
  ⟨elevenOneShape157,elevenOneProof157⟩,
  ⟨elevenOneShape158,elevenOneProof158⟩,
  ⟨elevenOneShape159,elevenOneProof159⟩,
  ⟨elevenOneShape160,elevenOneProof160⟩,
  ⟨elevenOneShape161,elevenOneProof161⟩,
  ⟨elevenOneShape162,elevenOneProof162⟩,
  ⟨elevenOneShape163,elevenOneProof163⟩,
  ⟨elevenOneShape164,elevenOneProof164⟩,
  ⟨elevenOneShape165,elevenOneProof165⟩,
  ⟨elevenOneShape166,elevenOneProof166⟩,
  ⟨elevenOneShape167,elevenOneProof167⟩,
  ⟨elevenOneShape168,elevenOneProof168⟩,
  ⟨elevenOneShape169,elevenOneProof169⟩,
  ⟨elevenOneShape170,elevenOneProof170⟩,
  ⟨elevenOneShape171,elevenOneProof171⟩,
  ⟨elevenOneShape173,elevenOneProof173⟩,
  ⟨elevenOneShape174,elevenOneProof174⟩,
  ⟨elevenOneShape175,elevenOneProof175⟩,
  ⟨elevenOneShape176,elevenOneProof176⟩,
  ⟨elevenOneShape177,elevenOneProof177⟩,
  ⟨elevenOneShape178,elevenOneProof178⟩,
  ⟨elevenOneShape179,elevenOneProof179⟩,
  ⟨elevenOneShape180,elevenOneProof180⟩,
  ⟨elevenOneShape181,elevenOneProof181⟩,
  ⟨elevenOneShape182,elevenOneProof182⟩,
  ⟨elevenOneShape183,elevenOneProof183⟩,
  ⟨elevenOneShape184,elevenOneProof184⟩,
  ⟨elevenOneShape185,elevenOneProof185⟩,
  ⟨elevenOneShape186,elevenOneProof186⟩,
  ⟨elevenOneShape187,elevenOneProof187⟩,
  ⟨elevenOneShape188,elevenOneProof188⟩,
  ⟨elevenOneShape189,elevenOneProof189⟩,
  ⟨elevenOneShape191,elevenOneProof191⟩,
  ⟨elevenOneShape192,elevenOneProof192⟩,
  ⟨elevenOneShape193,elevenOneProof193⟩,
  ⟨elevenOneShape194,elevenOneProof194⟩,
  ⟨elevenOneShape195,elevenOneProof195⟩,
  ⟨elevenOneShape196,elevenOneProof196⟩,
  ⟨elevenOneShape197,elevenOneProof197⟩,
  ⟨elevenOneShape198,elevenOneProof198⟩,
  ⟨elevenOneShape199,elevenOneProof199⟩,
  ⟨elevenOneShape200,elevenOneProof200⟩,
  ⟨elevenOneShape201,elevenOneProof201⟩,
  ⟨elevenOneShape203,elevenOneProof203⟩,
  ⟨elevenOneShape204,elevenOneProof204⟩,
  ⟨elevenOneShape205,elevenOneProof205⟩,
  ⟨elevenOneShape206,elevenOneProof206⟩,
  ⟨elevenOneShape207,elevenOneProof207⟩,
  ⟨elevenOneShape209,elevenOneProof209⟩,
  ⟨elevenOneShape210,elevenOneProof210⟩,
  ⟨elevenOneShape211,elevenOneProof211⟩,
  ⟨elevenOneShape213,elevenOneProof213⟩
]

theorem elevenOne_cover : ∀ s ∈ elevenOneChoices, s=[(1,10)] ∨
    s ∈ elevenOneCuts.map ElevenOneCut.s ∨ s ∈ elevenOneProofs.map Sigma.fst :=
  by decide +kernel

#print axioms elevenOne_cover
end UnionClosedBoundary.FiniteMask
