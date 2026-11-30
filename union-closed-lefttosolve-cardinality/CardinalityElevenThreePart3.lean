import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape14 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (4,1)]
private def elevenThreeCombo14 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 10),
  (28, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (23, .known 2043)
]
def elevenThreeProof14 : ShapeUnsat 11 elevenThreeShape14 [] := .leaf elevenThreeCombo14 (by decide +kernel)

def elevenThreeShape15 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (5,0)]
private def elevenThreeCombo15 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 6),
  (28, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (23, .known 2043)
]
def elevenThreeProof15 : ShapeUnsat 11 elevenThreeShape15 [] := .leaf elevenThreeCombo15 (by decide +kernel)

def elevenThreeShape16 : OmissionShape := [(1,0), (1,0), (1,0), (2,2), (2,2)]
private def elevenThreeCombo16 : ShapeLPCombo 11 := [
  (137, .union 7 97),
  (19, .union 7 98),
  (238, .union 7 1920),
  (82, .union 35 1092),
  (55, .union 35 1537),
  (145, .union 35 1540),
  (124, .union 37 578),
  (26, .union 37 1030),
  (75, .union 37 1090),
  (56, .union 37 1920),
  (8, .union 38 69),
  (18, .union 38 120),
  (130, .union 38 515),
  (125, .union 38 1089),
  (107, .union 39 1030),
  (96, .union 39 1538),
  (16, .union 67 120),
  (80, .union 67 518),
  (70, .union 67 1031),
  (83, .union 67 1537),
  (129, .union 69 548),
  (113, .union 69 1027),
  (82, .union 70 515),
  (21, .union 70 517),
  (146, .union 70 546),
  (58, .union 98 515),
  (28, .union 98 519),
  (31, .union 98 1057),
  (19, .union 100 548),
  (117, .union 100 1031),
  (123, .union 120 517),
  (128, .union 120 1030),
  (127, .union 517 1057),
  (151, .union 518 1029),
  (37, .union 518 1092),
  (1, .union 518 1920),
  (3, .union 519 546),
  (157, .union 519 1060),
  (157, .union 545 1027),
  (8, .union 546 1537),
  (9, .union 548 1030),
  (119, .union 577 1029),
  (6, .union 577 1092),
  (49, .union 1090 1538),
  (15, .score 0),
  (15, .score 1),
  (15, .score 2),
  (31, .score 5),
  (36, .score 6),
  (33, .score 9),
  (33, .score 10),
  (1947, .known 2047),
  (1458, .known 2046),
  (1456, .known 2045),
  (1456, .known 2043)
]
private def elevenThreeMask16 : ℕ := 32190769685064226885268488490722752588615794655197303678500707718944987002785463435933454790506229314249306916244300294788662354286311621231520857997158082026333918806539230721898117682395428602002539111736419545525443158014819118809532359677660394930081905266297193489538285234752798066740638219969095600191475832189225147837878146647060518339275785048389023858057192354573080991306992159269943746898523096385109813658291016316575089142792625500812523422655760740563197856240210870091934118125029852993072092418616680402943590761662469223976496888617087435414888608108117011285901117368675732903450251678183275364481
private theorem elevenThreeMask16_checked : binaryLPSlots 11 elevenThreeShape16 elevenThreeMask16 := by decide +kernel
def elevenThreeProof16 : ShapeUnsat 11 elevenThreeShape16 [] := .leaf elevenThreeCombo16 (lpPass_from_binaryGeneric elevenThreeShape16 (shapeKnown 11 elevenThreeShape16) [] elevenThreeCombo16 elevenThreeMask16 elevenThreeMask16_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape17 : OmissionShape := [(1,0), (1,0), (1,0), (2,2), (3,1)]
private def elevenThreeCombo17 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (5, .score 5),
  (5, .score 6),
  (10, .score 10),
  (302, .known 2047),
  (224, .known 2046),
  (224, .known 2045),
  (224, .known 2043)
]
def elevenThreeProof17 : ShapeUnsat 11 elevenThreeShape17 [] := .leaf elevenThreeCombo17 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
