import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape18 : OmissionShape := [(1,0), (1,0), (1,0), (2,2), (4,0)]
private def elevenThreeCombo18 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (6, .score 5),
  (6, .score 6),
  (8, .score 7),
  (294, .known 2047),
  (223, .known 2046),
  (232, .known 2045),
  (223, .known 2043)
]
def elevenThreeProof18 : ShapeUnsat 11 elevenThreeShape18 [] := .leaf elevenThreeCombo18 (by decide +kernel)

def elevenThreeShape19 : OmissionShape := [(1,0), (1,0), (1,0), (2,3), (3,0)]
private def elevenThreeCombo19 : ShapeLPCombo 11 := [
  (10, .union 7 193),
  (25, .union 7 195),
  (120, .union 7 196),
  (3, .union 7 224),
  (167, .union 7 1920),
  (31, .union 35 69),
  (31, .union 35 134),
  (37, .union 35 193),
  (136, .union 35 194),
  (46, .union 35 248),
  (31, .union 35 1857),
  (80, .union 37 193),
  (4, .union 37 197),
  (15, .union 37 198),
  (31, .union 37 1796),
  (167, .union 37 1856),
  (105, .union 38 224),
  (14, .union 38 1794),
  (78, .union 38 1795),
  (45, .union 38 1858),
  (45, .union 38 1922),
  (18, .union 38 1924),
  (79, .union 39 248),
  (164, .union 39 1793),
  (146, .union 67 1794),
  (88, .union 67 1796),
  (21, .union 69 1792),
  (10, .union 69 1795),
  (156, .union 69 1797),
  (194, .union 70 161),
  (33, .union 70 164),
  (141, .union 71 1796),
  (11, .union 97 161),
  (102, .union 97 164),
  (23, .union 97 1793),
  (70, .union 97 1826),
  (32, .union 98 1793),
  (144, .union 98 1794),
  (38, .union 98 1824),
  (126, .union 99 1828),
  (65, .union 100 131),
  (47, .union 100 134),
  (50, .union 100 135),
  (21, .union 100 164),
  (14, .union 100 165),
  (92, .union 101 135),
  (13, .union 101 1799),
  (60, .union 102 1798),
  (56, .union 102 1826),
  (146, .union 131 1792),
  (23, .union 131 1796),
  (177, .union 133 1792),
  (41, .union 133 1795),
  (148, .union 134 1824),
  (1, .union 161 1792),
  (70, .union 162 1795),
  (16, .union 162 1797),
  (128, .union 162 1825),
  (126, .union 163 1798),
  (42, .union 164 1826),
  (9, .union 165 1799),
  (82, .union 165 1824),
  (74, .union 166 1793),
  (26, .union 166 1825),
  (16, .union 166 1828),
  (14, .score 0),
  (13, .score 1),
  (15, .score 2),
  (17, .score 5),
  (28, .score 6),
  (28, .score 7),
  (40, .score 8),
  (1710, .known 2047),
  (1256, .known 2046),
  (1283, .known 2045),
  (1233, .known 2043)
]
private def elevenThreeMask19 : ℕ := 32190769685064226885268488490722752588615794660835912859365548520577870040245395327581400565697423736005724291350321282685654445343914324286983215807863841232531123492360067590271405895820057639011086863643888237539190169494817529015455707171320949839151330404755154578956021642413489656047038474861738322795576591833145252677597090299063669101103061781113920667101383601135729282435632533582906008902992940765291022804427970496473656937708608792340140107300153336218866152212426336880194611054457136850861156254539527399730841051061687877776849649156461770724095464632294858719500921617344223252921950923241541337217
private theorem elevenThreeMask19_checked : binaryLPSlots 11 elevenThreeShape19 elevenThreeMask19 := by decide +kernel
def elevenThreeProof19 : ShapeUnsat 11 elevenThreeShape19 [] := .leaf elevenThreeCombo19 (lpPass_from_binaryGeneric elevenThreeShape19 (shapeKnown 11 elevenThreeShape19) [] elevenThreeCombo19 elevenThreeMask19 elevenThreeMask19_checked (by decide +kernel) (by decide +kernel))

def elevenThreeShape21 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (3,2)]
private def elevenThreeCombo21 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (8, .score 3),
  (6, .score 9),
  (7, .score 10),
  (296, .known 2047),
  (226, .known 2046),
  (226, .known 2045),
  (226, .known 2043)
]
def elevenThreeProof21 : ShapeUnsat 11 elevenThreeShape21 [] := .leaf elevenThreeCombo21 (by decide +kernel)

def elevenThreeShape22 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (4,1)]
private def elevenThreeCombo22 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (27, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (23, .known 2043)
]
def elevenThreeProof22 : ShapeUnsat 11 elevenThreeShape22 [] := .leaf elevenThreeCombo22 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
