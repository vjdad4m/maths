import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape36 : OmissionShape := [(1,0), (1,0), (1,1), (2,0), (3,2)]
private def elevenThreeCombo36 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (7, .score 3),
  (4, .score 4),
  (5, .score 9),
  (5, .score 10),
  (289, .known 2047),
  (211, .known 2046),
  (211, .known 2045),
  (262, .known 2043)
]
def elevenThreeProof36 : ShapeUnsat 11 elevenThreeShape36 [] := .leaf elevenThreeCombo36 (by decide +kernel)

def elevenThreeShape37 : OmissionShape := [(1,0), (1,0), (1,1), (2,0), (4,1)]
private def elevenThreeCombo37 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (30, .known 2047),
  (20, .known 2046),
  (20, .known 2045),
  (27, .known 2043)
]
def elevenThreeProof37 : ShapeUnsat 11 elevenThreeShape37 [] := .leaf elevenThreeCombo37 (by decide +kernel)

def elevenThreeShape38 : OmissionShape := [(1,0), (1,0), (1,1), (2,0), (5,0)]
private def elevenThreeCombo38 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (29, .known 2047),
  (21, .known 2046),
  (21, .known 2045),
  (26, .known 2043)
]
def elevenThreeProof38 : ShapeUnsat 11 elevenThreeShape38 [] := .leaf elevenThreeCombo38 (by decide +kernel)

def elevenThreeShape39 : OmissionShape := [(1,0), (1,0), (1,1), (2,1), (2,2)]
private def elevenThreeCombo39 : ShapeLPCombo 11 := [
  (19, .union 11 113),
  (4, .union 11 1921),
  (11, .union 13 114),
  (22, .union 13 1922),
  (15, .union 14 67),
  (18, .union 14 1920),
  (20, .union 15 112),
  (1, .union 15 578),
  (6, .union 15 1923),
  (6, .union 76 515),
  (4, .union 76 1921),
  (10, .union 112 525),
  (5, .union 112 1920),
  (11, .union 113 524),
  (19, .union 114 1027),
  (6, .union 115 515),
  (13, .union 115 1038),
  (1, .union 120 1036),
  (9, .union 120 1920),
  (3, .union 124 522),
  (1, .union 124 624),
  (7, .union 124 1033),
  (3, .union 515 1034),
  (13, .union 515 1037),
  (1, .union 521 625),
  (12, .union 521 1136),
  (10, .union 522 1537),
  (2, .union 523 1538),
  (12, .union 524 1538),
  (5, .union 525 1027),
  (15, .union 526 624),
  (5, .union 577 1033),
  (4, .union 578 1090),
  (1, .union 624 1138),
  (2, .union 625 1034),
  (4, .union 1027 1089),
  (7, .union 1034 1537),
  (7, .union 1036 1539),
  (14, .union 1036 1921),
  (4, .union 1136 1538),
  (1, .score 0),
  (1, .score 1),
  (4, .score 3),
  (5, .score 6),
  (3, .score 9),
  (3, .score 10),
  (190, .known 2047),
  (142, .known 2046),
  (142, .known 2045),
  (173, .known 2043)
]
private def elevenThreeMask39 : ℕ := 32198164542026668066704600015741285674126532085327476406357549901128419071022027069793796653795758084160586359343972567627190240014072872749071232785309758236548438870653299718830377275379629388560160977967829975791612254036176205550584677912613929921874270954180481922710188504189952134325035221109848313367387271788630111812251990862303950203253212731649418788309116853620858359973118104179642017382251995591694823102903469870804577836325523552022796283810040465214320281065940111069837386103736410352883530329465194132319675980086932705979028130242669017130951322849683022167885531123901770171692072454510333716481
private theorem elevenThreeMask39_checked : binaryLPSlots 11 elevenThreeShape39 elevenThreeMask39 := by decide +kernel
def elevenThreeProof39 : ShapeUnsat 11 elevenThreeShape39 [] := .leaf elevenThreeCombo39 (lpPass_from_binaryGeneric elevenThreeShape39 (shapeKnown 11 elevenThreeShape39) [] elevenThreeCombo39 elevenThreeMask39 elevenThreeMask39_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
