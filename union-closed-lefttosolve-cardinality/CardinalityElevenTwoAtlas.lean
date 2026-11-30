import CardinalityElevenTwoPart0
import CardinalityElevenTwoPart1
import CardinalityElevenTwoPart2
import CardinalityElevenTwoPart3
import CardinalityElevenTwoPart4
import CardinalityElevenTwoPart5
import CardinalityElevenTwoPart6
import CardinalityElevenTwoPart7
import CardinalityElevenTwoPart8
import CardinalityElevenTwoPart9
import CardinalityElevenTwoPart10
import CardinalityElevenTwoPart11
import CardinalityElevenTwoPart12
import CardinalityElevenTwoPart13
import CardinalityElevenTwoPart14
import CardinalityElevenTwoPart15
import CardinalityElevenTwoPart16
import CardinalityElevenTwoPart17
import CardinalityElevenTwoPart18
import CardinalityElevenTwoPart19
import CardinalityElevenTwoPart20
import CardinalityElevenTwoPart21
import CardinalityElevenTwoPart22
import CardinalityElevenTwoPart23
import CardinalityElevenTwoPart24
import CardinalityElevenTwoPart25
import CardinalityElevenTwoPart26
import CardinalityElevenTwoPart27
import CardinalityElevenTwoPart28
import CardinalityElevenTwoPart29
import CardinalityElevenTwoPart30
import CardinalityElevenTwoPart31
import CardinalityElevenTwoPart32
import CardinalityElevenTwoPart33
import CardinalityElevenTwoPart34
import CardinalityElevenTwoPart35
import CardinalityElevenTwoPart36
import CardinalityElevenTwoPart37
import CardinalityElevenTwoPart38
import CardinalityElevenTwoTree2
import CardinalityElevenTwoTree10
import CardinalityElevenTwoTree20
import CardinalityElevenTwoTree33
import CardinalityElevenTwoTree43
import CardinalityElevenTwoTree58
import CardinalityElevenTwoTree72
import CardinalityElevenTwoTree95
import CardinalityElevenTwoTree103
import CardinalityElevenTwoTree109
import CardinalityElevenTwoTree115
import CardinalityElevenTwoTree116
import CardinalityElevenTwoTree117
import CardinalityElevenTwoTree121
import CardinalityElevenTwoTree122
import CardinalityElevenTwoTree123
import CardinalityElevenTwoTree125
import CardinalityElevenTwoTree126
import CardinalityElevenTwoTree127
import CardinalityElevenTwoTree139
import CardinalityElevenTwoTree153
import CardinalityElevenTwoTree161
import CardinalityElevenTwoTree165
import CardinalityElevenTwoTree166
import CardinalityElevenTwoTree169
import CardinalityElevenTwoTree170
import CardinalityElevenTwoTree171
import CardinalityElevenTwoTree172
import CardinalityElevenTwoTree179
import CardinalityElevenTwoTree183
import CardinalityElevenTwoTree185
import CardinalityElevenTwoTree186
import CardinalityElevenTwoTree187
import CardinalityElevenTwoTree189
import CardinalityElevenTwoTree190
import CardinalityElevenTwoTree191
import CardinalityFiniteTwoUpper
import CardinalityNineOmissionShapeEnumeration

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape omissionShapeChoices)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

structure ElevenTwoCut where
  s : OmissionShape
  c : ℕ
  r : ℕ
  valid : twoUpperCheck 11 s c r
  width : 11-rank 11 c ≤ 10

def elevenTwoCut128 : ElevenTwoCut := ⟨[(1,0), (1,9)], 2, 2046,
  by decide +kernel, by decide +kernel⟩

def elevenTwoCuts : List ElevenTwoCut := [elevenTwoCut128]

def elevenTwoChoices : List OmissionShape :=
  (omissionShapeChoices 11 11 0).filter (fun s => (shapeCoatoms 11 s).toFinset.card=2)

def elevenTwoProofs : List (Σ s : OmissionShape, ShapeUnsat 11 s []) := [
  ⟨elevenTwoShape0,elevenTwoProof0⟩,
  ⟨elevenTwoShape1,elevenTwoProof1⟩,
  ⟨elevenTwoShape2,elevenTwoProof2⟩,
  ⟨elevenTwoShape3,elevenTwoProof3⟩,
  ⟨elevenTwoShape4,elevenTwoProof4⟩,
  ⟨elevenTwoShape5,elevenTwoProof5⟩,
  ⟨elevenTwoShape6,elevenTwoProof6⟩,
  ⟨elevenTwoShape7,elevenTwoProof7⟩,
  ⟨elevenTwoShape8,elevenTwoProof8⟩,
  ⟨elevenTwoShape9,elevenTwoProof9⟩,
  ⟨elevenTwoShape10,elevenTwoProof10⟩,
  ⟨elevenTwoShape11,elevenTwoProof11⟩,
  ⟨elevenTwoShape12,elevenTwoProof12⟩,
  ⟨elevenTwoShape13,elevenTwoProof13⟩,
  ⟨elevenTwoShape14,elevenTwoProof14⟩,
  ⟨elevenTwoShape15,elevenTwoProof15⟩,
  ⟨elevenTwoShape16,elevenTwoProof16⟩,
  ⟨elevenTwoShape17,elevenTwoProof17⟩,
  ⟨elevenTwoShape18,elevenTwoProof18⟩,
  ⟨elevenTwoShape19,elevenTwoProof19⟩,
  ⟨elevenTwoShape20,elevenTwoProof20⟩,
  ⟨elevenTwoShape21,elevenTwoProof21⟩,
  ⟨elevenTwoShape22,elevenTwoProof22⟩,
  ⟨elevenTwoShape23,elevenTwoProof23⟩,
  ⟨elevenTwoShape24,elevenTwoProof24⟩,
  ⟨elevenTwoShape25,elevenTwoProof25⟩,
  ⟨elevenTwoShape26,elevenTwoProof26⟩,
  ⟨elevenTwoShape27,elevenTwoProof27⟩,
  ⟨elevenTwoShape28,elevenTwoProof28⟩,
  ⟨elevenTwoShape29,elevenTwoProof29⟩,
  ⟨elevenTwoShape30,elevenTwoProof30⟩,
  ⟨elevenTwoShape31,elevenTwoProof31⟩,
  ⟨elevenTwoShape32,elevenTwoProof32⟩,
  ⟨elevenTwoShape33,elevenTwoProof33⟩,
  ⟨elevenTwoShape34,elevenTwoProof34⟩,
  ⟨elevenTwoShape35,elevenTwoProof35⟩,
  ⟨elevenTwoShape36,elevenTwoProof36⟩,
  ⟨elevenTwoShape37,elevenTwoProof37⟩,
  ⟨elevenTwoShape38,elevenTwoProof38⟩,
  ⟨elevenTwoShape39,elevenTwoProof39⟩,
  ⟨elevenTwoShape40,elevenTwoProof40⟩,
  ⟨elevenTwoShape41,elevenTwoProof41⟩,
  ⟨elevenTwoShape42,elevenTwoProof42⟩,
  ⟨elevenTwoShape43,elevenTwoProof43⟩,
  ⟨elevenTwoShape44,elevenTwoProof44⟩,
  ⟨elevenTwoShape45,elevenTwoProof45⟩,
  ⟨elevenTwoShape46,elevenTwoProof46⟩,
  ⟨elevenTwoShape47,elevenTwoProof47⟩,
  ⟨elevenTwoShape48,elevenTwoProof48⟩,
  ⟨elevenTwoShape49,elevenTwoProof49⟩,
  ⟨elevenTwoShape50,elevenTwoProof50⟩,
  ⟨elevenTwoShape51,elevenTwoProof51⟩,
  ⟨elevenTwoShape52,elevenTwoProof52⟩,
  ⟨elevenTwoShape53,elevenTwoProof53⟩,
  ⟨elevenTwoShape54,elevenTwoProof54⟩,
  ⟨elevenTwoShape55,elevenTwoProof55⟩,
  ⟨elevenTwoShape56,elevenTwoProof56⟩,
  ⟨elevenTwoShape57,elevenTwoProof57⟩,
  ⟨elevenTwoShape58,elevenTwoProof58⟩,
  ⟨elevenTwoShape59,elevenTwoProof59⟩,
  ⟨elevenTwoShape60,elevenTwoProof60⟩,
  ⟨elevenTwoShape61,elevenTwoProof61⟩,
  ⟨elevenTwoShape62,elevenTwoProof62⟩,
  ⟨elevenTwoShape63,elevenTwoProof63⟩,
  ⟨elevenTwoShape64,elevenTwoProof64⟩,
  ⟨elevenTwoShape65,elevenTwoProof65⟩,
  ⟨elevenTwoShape66,elevenTwoProof66⟩,
  ⟨elevenTwoShape67,elevenTwoProof67⟩,
  ⟨elevenTwoShape68,elevenTwoProof68⟩,
  ⟨elevenTwoShape69,elevenTwoProof69⟩,
  ⟨elevenTwoShape70,elevenTwoProof70⟩,
  ⟨elevenTwoShape71,elevenTwoProof71⟩,
  ⟨elevenTwoShape72,elevenTwoProof72⟩,
  ⟨elevenTwoShape73,elevenTwoProof73⟩,
  ⟨elevenTwoShape74,elevenTwoProof74⟩,
  ⟨elevenTwoShape75,elevenTwoProof75⟩,
  ⟨elevenTwoShape76,elevenTwoProof76⟩,
  ⟨elevenTwoShape77,elevenTwoProof77⟩,
  ⟨elevenTwoShape78,elevenTwoProof78⟩,
  ⟨elevenTwoShape79,elevenTwoProof79⟩,
  ⟨elevenTwoShape80,elevenTwoProof80⟩,
  ⟨elevenTwoShape81,elevenTwoProof81⟩,
  ⟨elevenTwoShape82,elevenTwoProof82⟩,
  ⟨elevenTwoShape83,elevenTwoProof83⟩,
  ⟨elevenTwoShape84,elevenTwoProof84⟩,
  ⟨elevenTwoShape85,elevenTwoProof85⟩,
  ⟨elevenTwoShape86,elevenTwoProof86⟩,
  ⟨elevenTwoShape87,elevenTwoProof87⟩,
  ⟨elevenTwoShape88,elevenTwoProof88⟩,
  ⟨elevenTwoShape89,elevenTwoProof89⟩,
  ⟨elevenTwoShape90,elevenTwoProof90⟩,
  ⟨elevenTwoShape91,elevenTwoProof91⟩,
  ⟨elevenTwoShape92,elevenTwoProof92⟩,
  ⟨elevenTwoShape93,elevenTwoProof93⟩,
  ⟨elevenTwoShape94,elevenTwoProof94⟩,
  ⟨elevenTwoShape95,elevenTwoProof95⟩,
  ⟨elevenTwoShape96,elevenTwoProof96⟩,
  ⟨elevenTwoShape97,elevenTwoProof97⟩,
  ⟨elevenTwoShape98,elevenTwoProof98⟩,
  ⟨elevenTwoShape99,elevenTwoProof99⟩,
  ⟨elevenTwoShape100,elevenTwoProof100⟩,
  ⟨elevenTwoShape101,elevenTwoProof101⟩,
  ⟨elevenTwoShape102,elevenTwoProof102⟩,
  ⟨elevenTwoShape103,elevenTwoProof103⟩,
  ⟨elevenTwoShape104,elevenTwoProof104⟩,
  ⟨elevenTwoShape105,elevenTwoProof105⟩,
  ⟨elevenTwoShape106,elevenTwoProof106⟩,
  ⟨elevenTwoShape107,elevenTwoProof107⟩,
  ⟨elevenTwoShape108,elevenTwoProof108⟩,
  ⟨elevenTwoShape109,elevenTwoProof109⟩,
  ⟨elevenTwoShape110,elevenTwoProof110⟩,
  ⟨elevenTwoShape111,elevenTwoProof111⟩,
  ⟨elevenTwoShape112,elevenTwoProof112⟩,
  ⟨elevenTwoShape113,elevenTwoProof113⟩,
  ⟨elevenTwoShape114,elevenTwoProof114⟩,
  ⟨elevenTwoShape115,elevenTwoProof115⟩,
  ⟨elevenTwoShape116,elevenTwoProof116⟩,
  ⟨elevenTwoShape117,elevenTwoProof117⟩,
  ⟨elevenTwoShape118,elevenTwoProof118⟩,
  ⟨elevenTwoShape119,elevenTwoProof119⟩,
  ⟨elevenTwoShape120,elevenTwoProof120⟩,
  ⟨elevenTwoShape121,elevenTwoProof121⟩,
  ⟨elevenTwoShape122,elevenTwoProof122⟩,
  ⟨elevenTwoShape123,elevenTwoProof123⟩,
  ⟨elevenTwoShape124,elevenTwoProof124⟩,
  ⟨elevenTwoShape125,elevenTwoProof125⟩,
  ⟨elevenTwoShape126,elevenTwoProof126⟩,
  ⟨elevenTwoShape127,elevenTwoProof127⟩,
  ⟨elevenTwoShape129,elevenTwoProof129⟩,
  ⟨elevenTwoShape130,elevenTwoProof130⟩,
  ⟨elevenTwoShape131,elevenTwoProof131⟩,
  ⟨elevenTwoShape132,elevenTwoProof132⟩,
  ⟨elevenTwoShape133,elevenTwoProof133⟩,
  ⟨elevenTwoShape134,elevenTwoProof134⟩,
  ⟨elevenTwoShape135,elevenTwoProof135⟩,
  ⟨elevenTwoShape136,elevenTwoProof136⟩,
  ⟨elevenTwoShape137,elevenTwoProof137⟩,
  ⟨elevenTwoShape138,elevenTwoProof138⟩,
  ⟨elevenTwoShape139,elevenTwoProof139⟩,
  ⟨elevenTwoShape140,elevenTwoProof140⟩,
  ⟨elevenTwoShape141,elevenTwoProof141⟩,
  ⟨elevenTwoShape142,elevenTwoProof142⟩,
  ⟨elevenTwoShape143,elevenTwoProof143⟩,
  ⟨elevenTwoShape144,elevenTwoProof144⟩,
  ⟨elevenTwoShape145,elevenTwoProof145⟩,
  ⟨elevenTwoShape146,elevenTwoProof146⟩,
  ⟨elevenTwoShape147,elevenTwoProof147⟩,
  ⟨elevenTwoShape148,elevenTwoProof148⟩,
  ⟨elevenTwoShape149,elevenTwoProof149⟩,
  ⟨elevenTwoShape150,elevenTwoProof150⟩,
  ⟨elevenTwoShape151,elevenTwoProof151⟩,
  ⟨elevenTwoShape152,elevenTwoProof152⟩,
  ⟨elevenTwoShape153,elevenTwoProof153⟩,
  ⟨elevenTwoShape154,elevenTwoProof154⟩,
  ⟨elevenTwoShape155,elevenTwoProof155⟩,
  ⟨elevenTwoShape156,elevenTwoProof156⟩,
  ⟨elevenTwoShape157,elevenTwoProof157⟩,
  ⟨elevenTwoShape158,elevenTwoProof158⟩,
  ⟨elevenTwoShape159,elevenTwoProof159⟩,
  ⟨elevenTwoShape160,elevenTwoProof160⟩,
  ⟨elevenTwoShape161,elevenTwoProof161⟩,
  ⟨elevenTwoShape162,elevenTwoProof162⟩,
  ⟨elevenTwoShape163,elevenTwoProof163⟩,
  ⟨elevenTwoShape164,elevenTwoProof164⟩,
  ⟨elevenTwoShape165,elevenTwoProof165⟩,
  ⟨elevenTwoShape166,elevenTwoProof166⟩,
  ⟨elevenTwoShape167,elevenTwoProof167⟩,
  ⟨elevenTwoShape168,elevenTwoProof168⟩,
  ⟨elevenTwoShape169,elevenTwoProof169⟩,
  ⟨elevenTwoShape170,elevenTwoProof170⟩,
  ⟨elevenTwoShape171,elevenTwoProof171⟩,
  ⟨elevenTwoShape172,elevenTwoProof172⟩,
  ⟨elevenTwoShape173,elevenTwoProof173⟩,
  ⟨elevenTwoShape174,elevenTwoProof174⟩,
  ⟨elevenTwoShape175,elevenTwoProof175⟩,
  ⟨elevenTwoShape176,elevenTwoProof176⟩,
  ⟨elevenTwoShape177,elevenTwoProof177⟩,
  ⟨elevenTwoShape178,elevenTwoProof178⟩,
  ⟨elevenTwoShape179,elevenTwoProof179⟩,
  ⟨elevenTwoShape180,elevenTwoProof180⟩,
  ⟨elevenTwoShape181,elevenTwoProof181⟩,
  ⟨elevenTwoShape182,elevenTwoProof182⟩,
  ⟨elevenTwoShape183,elevenTwoProof183⟩,
  ⟨elevenTwoShape184,elevenTwoProof184⟩,
  ⟨elevenTwoShape185,elevenTwoProof185⟩,
  ⟨elevenTwoShape186,elevenTwoProof186⟩,
  ⟨elevenTwoShape187,elevenTwoProof187⟩,
  ⟨elevenTwoShape188,elevenTwoProof188⟩,
  ⟨elevenTwoShape189,elevenTwoProof189⟩,
  ⟨elevenTwoShape190,elevenTwoProof190⟩,
  ⟨elevenTwoShape191,elevenTwoProof191⟩
]

theorem elevenTwo_cover : ∀ s ∈ elevenTwoChoices, s=[(1,10)] ∨
    s ∈ elevenTwoCuts.map ElevenTwoCut.s ∨ s ∈ elevenTwoProofs.map Sigma.fst :=
  by decide +kernel

#print axioms elevenTwo_cover
end UnionClosedBoundary.FiniteMask
