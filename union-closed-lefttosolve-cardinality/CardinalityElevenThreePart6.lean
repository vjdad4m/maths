import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape28 : OmissionShape := [(1,0), (1,0), (1,0), (4,4)]
private def elevenThreeCombo28 : ShapeLPCombo 11 := [
  (18, .union 7 772),
  (5, .union 7 1154),
  (8, .union 131 261),
  (14, .union 131 1538),
  (5, .union 133 518),
  (3, .union 133 1027),
  (15, .union 133 1537),
  (5, .union 134 259),
  (3, .union 134 386),
  (4, .union 134 517),
  (6, .union 134 644),
  (18, .union 259 1284),
  (15, .union 261 386),
  (18, .union 262 1153),
  (10, .union 385 642),
  (6, .union 385 1029),
  (6, .union 385 1792),
  (18, .union 388 769),
  (7, .union 515 896),
  (15, .union 515 1030),
  (19, .union 517 1027),
  (7, .union 518 1156),
  (6, .union 518 1540),
  (17, .union 641 770),
  (5, .union 641 1540),
  (7, .union 642 1537),
  (11, .union 644 1792),
  (5, .union 769 1156),
  (10, .union 896 1281),
  (17, .union 1029 1282),
  (2, .union 1030 1153),
  (1, .union 1030 1282),
  (3, .union 1153 1538),
  (13, .union 1154 1281),
  (6, .union 1156 1540),
  (2, .score 0),
  (3, .score 1),
  (3, .score 2),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (3, .score 10),
  (220, .known 2047),
  (153, .known 2046),
  (138, .known 2045),
  (138, .known 2043)
]
def elevenThreeProof28 : ShapeUnsat 11 elevenThreeShape28 [] := .leaf elevenThreeCombo28 (by decide +kernel)

def elevenThreeShape29 : OmissionShape := [(1,0), (1,0), (1,0), (5,3)]
private def elevenThreeCombo29 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (33, .known 2047),
  (27, .known 2046),
  (18, .known 2045),
  (18, .known 2043)
]
def elevenThreeProof29 : ShapeUnsat 11 elevenThreeShape29 [] := .leaf elevenThreeCombo29 (by decide +kernel)

def elevenThreeShape30 : OmissionShape := [(1,0), (1,0), (1,0), (6,2)]
private def elevenThreeCombo30 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 9),
  (1, .score 10),
  (34, .known 2047),
  (22, .known 2046),
  (20, .known 2045),
  (20, .known 2043)
]
def elevenThreeProof30 : ShapeUnsat 11 elevenThreeShape30 [] := .leaf elevenThreeCombo30 (by decide +kernel)

def elevenThreeShape31 : OmissionShape := [(1,0), (1,0), (1,0), (7,1)]
private def elevenThreeCombo31 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (3, .known 2045),
  (28, .known 2043)
]
def elevenThreeProof31 : ShapeUnsat 11 elevenThreeShape31 [] := .leaf elevenThreeCombo31 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
