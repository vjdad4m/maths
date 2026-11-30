import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape100 : OmissionShape := [(1,0), (1,2), (5,2)]
private def elevenTwoCombo100 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (38, .known 2047),
  (24, .known 2046),
  (34, .known 2045)
]
def elevenTwoProof100 : ShapeUnsat 11 elevenTwoShape100 [] := .leaf elevenTwoCombo100 (by decide +kernel)

def elevenTwoShape101 : OmissionShape := [(1,0), (1,2), (6,1)]
private def elevenTwoCombo101 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof101 : ShapeUnsat 11 elevenTwoShape101 [] := .leaf elevenTwoCombo101 (by decide +kernel)

def elevenTwoShape102 : OmissionShape := [(1,0), (1,2), (7,0)]
private def elevenTwoCombo102 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 4),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof102 : ShapeUnsat 11 elevenTwoShape102 [] := .leaf elevenTwoCombo102 (by decide +kernel)

def elevenTwoShape104 : OmissionShape := [(1,0), (1,3), (2,0), (2,2)]
private def elevenTwoCombo104 : ShapeLPCombo 11 := [
  (1372, .union 13 112),
  (865, .union 13 536),
  (119, .union 13 1044),
  (488, .union 13 1921),
  (954, .union 21 624),
  (1666, .union 21 1121),
  (225, .union 21 1552),
  (1751, .union 25 608),
  (1093, .union 25 1921),
  (148, .union 28 100),
  (235, .union 28 521),
  (814, .union 28 1120),
  (700, .union 28 1136),
  (25, .union 29 97),
  (628, .union 29 525),
  (746, .union 29 1540),
  (978, .union 30 97),
  (794, .union 30 517),
  (431, .union 30 1936),
  (711, .union 31 97),
  (815, .union 31 105),
  (809, .union 97 1544),
  (1466, .union 97 1920),
  (1030, .union 100 529),
  (729, .union 100 1033),
  (1134, .union 100 1537),
  (982, .union 101 521),
  (954, .union 101 616),
  (664, .union 101 1033),
  (271, .union 101 1921),
  (831, .union 104 529),
  (1353, .union 104 532),
  (858, .union 104 1920),
  (279, .union 105 517),
  (487, .union 105 536),
  (217, .union 105 1029),
  (1073, .union 105 1041),
  (662, .union 108 113),
  (485, .union 108 116),
  (506, .union 108 1121),
  (855, .union 109 609),
  (1234, .union 112 1044),
  (435, .union 112 1921),
  (1129, .union 113 1029),
  (1080, .union 113 1036),
  (954, .union 116 612),
  (214, .union 116 1928),
  (579, .union 117 524),
  (276, .union 117 1045),
  (746, .union 120 608),
  (907, .union 120 1033),
  (155, .union 121 1045),
  (700, .union 121 1049),
  (1227, .union 517 1041),
  (1083, .union 521 1120),
  (273, .union 524 1036),
  (501, .union 524 1920),
  (72, .union 525 529),
  (367, .union 529 1936),
  (700, .union 533 1124),
  (700, .union 537 1048),
  (653, .union 609 1048),
  (601, .union 609 1120),
  (63, .union 609 1540),
  (954, .union 1029 1128),
  (269, .union 1037 1045),
  (431, .union 1037 1924),
  (254, .union 1124 1136),
  (254, .union 1537 1632),
  (367, .union 1537 1924),
  (584, .union 1552 1928),
  (89, .score 0),
  (225, .score 2),
  (225, .score 3),
  (225, .score 4),
  (286, .score 5),
  (302, .score 9),
  (302, .score 10),
  (18188, .known 2047),
  (14659, .known 2046),
  (16534, .known 2045)
]
private def elevenTwoMask104 : ℕ := 30701155766240579070769261964621498293439691478413811656844073064332756806395031792963055243153524958390271095628122326336369864465919714742965612426415867100743955012455862197909083184803234785788833835499754487350231591112914297526805830362327347097787795719192412808052063889079241932336894704900782024264767644786336711242561983894557241178292229460580751426941565164785216368804899414457092633364284956620618474121929423443957554084594521556197775960373671379006934896761139292776071226452246929095300552129407754511256807506631312030407752965632000613960526864139298936049516204714237040070151733757280480403457
private theorem elevenTwoMask104_checked : binaryLPSlots 11 elevenTwoShape104 elevenTwoMask104 := by decide +kernel
def elevenTwoProof104 : ShapeUnsat 11 elevenTwoShape104 [] := .leaf elevenTwoCombo104 (lpPass_from_binaryGeneric elevenTwoShape104 (shapeKnown 11 elevenTwoShape104) [] elevenTwoCombo104 elevenTwoMask104 elevenTwoMask104_checked (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
