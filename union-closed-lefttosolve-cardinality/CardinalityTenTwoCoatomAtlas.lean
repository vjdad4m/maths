import CardinalityTenTwoLeafPart0
import CardinalityTenTwoLeafPart1
import CardinalityTenTwoLeafPart2
import CardinalityTenTwoLeafPart3
import CardinalityTenTwoLeafPart4
import CardinalityTenTwoLeafPart5
import CardinalityTenTwoLeafPart6
import CardinalityTenTwoLeafPart7
import CardinalityTenTwoLeafPart8
import CardinalityTenTwoLeafPart9
import CardinalityTenTwoLeafPart10
import CardinalityTenTwoLeafPart11
import CardinalityTenTwoLeafPart12
import CardinalityTenTwoLeafPart13
import CardinalityTenTwoLeafPart14
import CardinalityTenTwoLeafPart15
import CardinalityTenTwoLeafPart16
import CardinalityTenTwoLeafPart17
import CardinalityTenTwoLeafPart18
import CardinalityTenTwoLeafPart19
import CardinalityTenTwoLeafPart20
import CardinalityTenOrbitCert133
import CardinalityTenOrbitCert147
import CardinalityTenOrbitCert190
import CardinalityTenOrbitCert222
import CardinalityTenOrbitCert226
import CardinalityTenOrbitCert227
import CardinalityTenOrbitCert228
import CardinalityTenOrbitCert321
import CardinalityTenOrbitCert322
import CardinalityTenOrbitCert364
import CardinalityTenOrbitCert384
import CardinalityTenOrbitCert397
import CardinalityNineOmissionShapeEnumeration
import CardinalityFiniteTwoUpper

namespace UnionClosedBoundary.FiniteMask
open Finset
open NineMask (OmissionShape omissionShapeChoices)

structure TenTwoCoatomBoard where
  s : OmissionShape
  proof : ShapeUnsat 10 s []

def tenTwoCoatomBoards : List OmissionShape :=
  (omissionShapeChoices 10 10 0).filter (fun s => (shapeCoatoms 10 s).toFinset.card = 2)

def tenTwoCoatomAtlas : List TenTwoCoatomBoard := [
  ⟨tenLeafShape127,tenLeafProof127⟩ ,
  ⟨tenLeafShape128,tenLeafProof128⟩ ,
  ⟨tenLeafShape129,tenLeafProof129⟩ ,
  ⟨tenLeafShape130,tenLeafProof130⟩ ,
  ⟨tenLeafShape131,tenLeafProof131⟩ ,
  ⟨tenLeafShape132,tenLeafProof132⟩ ,
  ⟨tenLeafShape134,tenLeafProof134⟩ ,
  ⟨tenLeafShape135,tenLeafProof135⟩ ,
  ⟨tenLeafShape136,tenLeafProof136⟩ ,
  ⟨tenLeafShape137,tenLeafProof137⟩ ,
  ⟨tenLeafShape138,tenLeafProof138⟩ ,
  ⟨tenLeafShape139,tenLeafProof139⟩ ,
  ⟨tenLeafShape140,tenLeafProof140⟩ ,
  ⟨tenLeafShape141,tenLeafProof141⟩ ,
  ⟨tenLeafShape142,tenLeafProof142⟩ ,
  ⟨tenLeafShape143,tenLeafProof143⟩ ,
  ⟨tenLeafShape144,tenLeafProof144⟩ ,
  ⟨tenLeafShape145,tenLeafProof145⟩ ,
  ⟨tenLeafShape146,tenLeafProof146⟩ ,
  ⟨tenLeafShape148,tenLeafProof148⟩ ,
  ⟨tenLeafShape149,tenLeafProof149⟩ ,
  ⟨tenLeafShape150,tenLeafProof150⟩ ,
  ⟨tenLeafShape151,tenLeafProof151⟩ ,
  ⟨tenLeafShape152,tenLeafProof152⟩ ,
  ⟨tenLeafShape153,tenLeafProof153⟩ ,
  ⟨tenLeafShape154,tenLeafProof154⟩ ,
  ⟨tenLeafShape155,tenLeafProof155⟩ ,
  ⟨tenLeafShape156,tenLeafProof156⟩ ,
  ⟨tenLeafShape157,tenLeafProof157⟩ ,
  ⟨tenLeafShape158,tenLeafProof158⟩ ,
  ⟨tenLeafShape159,tenLeafProof159⟩ ,
  ⟨tenLeafShape180,tenLeafProof180⟩ ,
  ⟨tenLeafShape181,tenLeafProof181⟩ ,
  ⟨tenLeafShape182,tenLeafProof182⟩ ,
  ⟨tenLeafShape183,tenLeafProof183⟩ ,
  ⟨tenLeafShape184,tenLeafProof184⟩ ,
  ⟨tenLeafShape185,tenLeafProof185⟩ ,
  ⟨tenLeafShape186,tenLeafProof186⟩ ,
  ⟨tenLeafShape187,tenLeafProof187⟩ ,
  ⟨tenLeafShape188,tenLeafProof188⟩ ,
  ⟨tenLeafShape189,tenLeafProof189⟩ ,
  ⟨tenLeafShape191,tenLeafProof191⟩ ,
  ⟨tenLeafShape192,tenLeafProof192⟩ ,
  ⟨tenLeafShape193,tenLeafProof193⟩ ,
  ⟨tenLeafShape194,tenLeafProof194⟩ ,
  ⟨tenLeafShape195,tenLeafProof195⟩ ,
  ⟨tenLeafShape196,tenLeafProof196⟩ ,
  ⟨tenLeafShape197,tenLeafProof197⟩ ,
  ⟨tenLeafShape203,tenLeafProof203⟩ ,
  ⟨tenLeafShape204,tenLeafProof204⟩ ,
  ⟨tenLeafShape205,tenLeafProof205⟩ ,
  ⟨tenLeafShape206,tenLeafProof206⟩ ,
  ⟨tenLeafShape207,tenLeafProof207⟩ ,
  ⟨tenLeafShape208,tenLeafProof208⟩ ,
  ⟨tenLeafShape209,tenLeafProof209⟩ ,
  ⟨tenLeafShape210,tenLeafProof210⟩ ,
  ⟨tenLeafShape211,tenLeafProof211⟩ ,
  ⟨tenLeafShape212,tenLeafProof212⟩ ,
  ⟨tenLeafShape213,tenLeafProof213⟩ ,
  ⟨tenLeafShape214,tenLeafProof214⟩ ,
  ⟨tenLeafShape216,tenLeafProof216⟩ ,
  ⟨tenLeafShape217,tenLeafProof217⟩ ,
  ⟨tenLeafShape218,tenLeafProof218⟩ ,
  ⟨tenLeafShape219,tenLeafProof219⟩ ,
  ⟨tenLeafShape220,tenLeafProof220⟩ ,
  ⟨tenLeafShape221,tenLeafProof221⟩ ,
  ⟨tenLeafShape223,tenLeafProof223⟩ ,
  ⟨tenLeafShape224,tenLeafProof224⟩ ,
  ⟨tenLeafShape225,tenLeafProof225⟩ ,
  ⟨tenLeafShape294,tenLeafProof294⟩ ,
  ⟨tenLeafShape295,tenLeafProof295⟩ ,
  ⟨tenLeafShape296,tenLeafProof296⟩ ,
  ⟨tenLeafShape297,tenLeafProof297⟩ ,
  ⟨tenLeafShape298,tenLeafProof298⟩ ,
  ⟨tenLeafShape299,tenLeafProof299⟩ ,
  ⟨tenLeafShape300,tenLeafProof300⟩ ,
  ⟨tenLeafShape301,tenLeafProof301⟩ ,
  ⟨tenLeafShape302,tenLeafProof302⟩ ,
  ⟨tenLeafShape303,tenLeafProof303⟩ ,
  ⟨tenLeafShape304,tenLeafProof304⟩ ,
  ⟨tenLeafShape305,tenLeafProof305⟩ ,
  ⟨tenLeafShape308,tenLeafProof308⟩ ,
  ⟨tenLeafShape309,tenLeafProof309⟩ ,
  ⟨tenLeafShape310,tenLeafProof310⟩ ,
  ⟨tenLeafShape311,tenLeafProof311⟩ ,
  ⟨tenLeafShape312,tenLeafProof312⟩ ,
  ⟨tenLeafShape313,tenLeafProof313⟩ ,
  ⟨tenLeafShape315,tenLeafProof315⟩ ,
  ⟨tenLeafShape316,tenLeafProof316⟩ ,
  ⟨tenLeafShape317,tenLeafProof317⟩ ,
  ⟨tenLeafShape318,tenLeafProof318⟩ ,
  ⟨tenLeafShape319,tenLeafProof319⟩ ,
  ⟨tenLeafShape320,tenLeafProof320⟩ ,
  ⟨tenLeafShape357,tenLeafProof357⟩ ,
  ⟨tenLeafShape358,tenLeafProof358⟩ ,
  ⟨tenLeafShape359,tenLeafProof359⟩ ,
  ⟨tenLeafShape360,tenLeafProof360⟩ ,
  ⟨tenLeafShape361,tenLeafProof361⟩ ,
  ⟨tenLeafShape362,tenLeafProof362⟩ ,
  ⟨tenLeafShape363,tenLeafProof363⟩ ,
  ⟨tenLeafShape383,tenLeafProof383⟩ ,
  ⟨tenOrbitShape133,tenOrbitProof133⟩ ,
  ⟨tenOrbitShape147,tenOrbitProof147⟩ ,
  ⟨tenOrbitShape190,tenOrbitProof190⟩ ,
  ⟨tenOrbitShape222,tenOrbitProof222⟩ ,
  ⟨tenOrbitShape226,tenOrbitProof226⟩ ,
  ⟨tenOrbitShape227,tenOrbitProof227⟩ ,
  ⟨tenOrbitShape228,tenOrbitProof228⟩ ,
  ⟨tenOrbitShape321,tenOrbitProof321⟩ ,
  ⟨tenOrbitShape322,tenOrbitProof322⟩ ,
  ⟨tenOrbitShape364,tenOrbitProof364⟩ ,
  ⟨tenOrbitShape384,tenOrbitProof384⟩ ,
  ⟨tenOrbitShape397,tenOrbitProof397⟩
]

set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
theorem tenTwoCoatomAtlas_covers : ∀ s∈tenTwoCoatomBoards,
    s=[(1,0),(1,8)] ∨ s∈tenTwoCoatomAtlas.map TenTwoCoatomBoard.s := by decide +kernel

#print axioms tenTwoCoatomAtlas_covers
end UnionClosedBoundary.FiniteMask
