import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape64 : OmissionShape := [(1,0), (1,0), (1,3), (2,0), (3,0)]
private def elevenThreeCombo64 : ShapeLPCombo 11 := [
  (77, .union 11 51),
  (78, .union 11 209),
  (57, .union 11 240),
  (53, .union 11 1826),
  (35, .union 19 41),
  (87, .union 19 1800),
  (142, .union 19 1824),
  (51, .union 25 194),
  (23, .union 25 195),
  (110, .union 25 1793),
  (90, .union 26 226),
  (94, .union 26 1795),
  (121, .union 27 224),
  (3, .union 35 200),
  (152, .union 35 208),
  (109, .union 35 216),
  (150, .union 41 195),
  (112, .union 42 209),
  (73, .union 42 1810),
  (121, .union 43 1802),
  (133, .union 49 1792),
  (52, .union 49 1795),
  (77, .union 50 201),
  (107, .union 50 1794),
  (43, .union 51 200),
  (40, .union 56 224),
  (65, .union 56 225),
  (114, .union 60 193),
  (139, .union 193 1800),
  (84, .union 193 1824),
  (143, .union 194 1801),
  (143, .union 194 1809),
  (143, .union 195 1825),
  (158, .union 200 1808),
  (52, .union 200 1810),
  (52, .union 201 240),
  (33, .union 201 1793),
  (50, .union 201 1794),
  (41, .union 202 1793),
  (172, .union 202 1794),
  (126, .union 203 1792),
  (86, .union 208 232),
  (18, .union 208 1810),
  (23, .union 209 232),
  (145, .union 210 1793),
  (67, .union 210 1808),
  (22, .union 224 1802),
  (37, .union 224 1826),
  (37, .union 224 1986),
  (88, .union 225 1792),
  (60, .union 225 1986),
  (122, .union 226 1795),
  (53, .union 1826 1986),
  (11, .score 0),
  (11, .score 1),
  (22, .score 3),
  (22, .score 4),
  (22, .score 5),
  (23, .score 6),
  (32, .score 8),
  (1568, .known 2047),
  (1200, .known 2046),
  (1200, .known 2045),
  (1426, .known 2043)
]
private def elevenThreeMask64 : ℕ := 32198193548990010950241547970871187046635381136644371952741448383925228770541079511331307266921772735524627135529181336209864748141956550817725833818665652034584200609901718835712075075640667936169267611901791740729352230383829142851143643006031766785067184534059451870774431627185040289631790997468879066709737315236584269541750163905955262719209905706801269099283156924876240619512578590041935274724160246486068571516282138950808503376812773797258207138597654602156941127877989066744418124797914091879459409464390127181521845577136414973693843353544641901410551463268411334525504213192678273942421945453296017213441
private theorem elevenThreeMask64_checked : binaryLPSlots 11 elevenThreeShape64 elevenThreeMask64 := by decide +kernel
def elevenThreeProof64 : ShapeUnsat 11 elevenThreeShape64 [] := .leaf elevenThreeCombo64 (lpPass_from_binaryGeneric elevenThreeShape64 (shapeKnown 11 elevenThreeShape64) [] elevenThreeCombo64 elevenThreeMask64 elevenThreeMask64_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape66 : OmissionShape := [(1,0), (1,0), (1,3), (3,2)]
private def elevenThreeCombo66 : ShapeLPCombo 11 := [
  (5, .union 11 60),
  (10, .union 11 1057),
  (17, .union 11 1984),
  (17, .union 19 521),
  (13, .union 19 1985),
  (1, .union 25 51),
  (9, .union 25 1058),
  (12, .union 25 1984),
  (11, .union 26 35),
  (12, .union 26 546),
  (11, .union 35 536),
  (5, .union 35 1034),
  (5, .union 35 1538),
  (8, .union 41 529),
  (2, .union 41 1041),
  (6, .union 41 1058),
  (7, .union 41 1986),
  (17, .union 42 515),
  (6, .union 42 560),
  (10, .union 43 530),
  (4, .union 43 1027),
  (11, .union 49 1033),
  (6, .union 49 1041),
  (7, .union 49 1064),
  (13, .union 50 545),
  (10, .union 50 1027),
  (5, .union 51 529),
  (9, .union 51 1027),
  (3, .union 56 515),
  (6, .union 56 560),
  (6, .union 56 1537),
  (12, .union 60 552),
  (1, .union 60 1064),
  (7, .union 515 1041),
  (2, .union 521 1986),
  (4, .union 522 1033),
  (15, .union 522 1042),
  (7, .union 529 1538),
  (9, .union 530 1034),
  (1, .union 536 1034),
  (6, .union 545 1057),
  (1, .union 545 1985),
  (7, .union 546 1048),
  (6, .union 1537 1986),
  (1, .score 0),
  (1, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (3, .score 9),
  (4, .score 10),
  (188, .known 2047),
  (141, .known 2046),
  (141, .known 2045),
  (171, .known 2043)
]
private def elevenThreeMask66 : ℕ := 32198193548990010950241547970871187046635381136644371952736318915755631461269438354510684828701047363213240686285607663336307319287551550783883798847272538122335329655282174946762156474446349296830115661470727700926167288439947979061649202113382479676770192760510251551050076929763722284413144087759225017418019649480746346947782708085210720202134036922696125880615121376343391219566404003120078878653301306557274556578641254445387952683710987576194705744129461736616030401658268913295385970548887930112905299174664597160932088707868714058903498013507196616259573701249741451252852816902205360669778557048362877061121
private theorem elevenThreeMask66_checked : binaryLPSlots 11 elevenThreeShape66 elevenThreeMask66 := by decide +kernel
def elevenThreeProof66 : ShapeUnsat 11 elevenThreeShape66 [] := .leaf elevenThreeCombo66 (lpPass_from_binaryGeneric elevenThreeShape66 (shapeKnown 11 elevenThreeShape66) [] elevenThreeCombo66 elevenThreeMask66 elevenThreeMask66_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape67 : OmissionShape := [(1,0), (1,0), (1,3), (4,1)]
private def elevenThreeCombo67 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (5, .score 3),
  (3, .score 4),
  (4, .score 5),
  (9, .score 10),
  (287, .known 2047),
  (213, .known 2046),
  (213, .known 2045),
  (261, .known 2043)
]
def elevenThreeProof67 : ShapeUnsat 11 elevenThreeShape67 [] := .leaf elevenThreeCombo67 (by decide +kernel)

def elevenThreeShape68 : OmissionShape := [(1,0), (1,0), (1,3), (5,0)]
private def elevenThreeCombo68 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (4, .score 3),
  (4, .score 4),
  (4, .score 5),
  (10, .score 6),
  (281, .known 2047),
  (219, .known 2046),
  (219, .known 2045),
  (256, .known 2043)
]
def elevenThreeProof68 : ShapeUnsat 11 elevenThreeShape68 [] := .leaf elevenThreeCombo68 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
