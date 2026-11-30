import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape9 : OmissionShape := [(1,0), (1,0), (2,0), (2,2), (3,0)]
private def elevenTwoCombo9 : ShapeLPCombo 11 := [
  (6, .union 13 240),
  (28, .union 13 1794),
  (16, .union 13 1856),
  (18, .union 14 194),
  (32, .union 14 240),
  (18, .union 15 193),
  (4, .union 15 1804),
  (20, .union 15 1920),
  (9, .union 67 142),
  (26, .union 67 1795),
  (3, .union 76 131),
  (1, .union 76 143),
  (24, .union 76 1793),
  (5, .union 76 1856),
  (21, .union 77 1792),
  (21, .union 78 131),
  (7, .union 131 1792),
  (3, .union 131 1804),
  (17, .union 140 1793),
  (14, .union 140 1794),
  (2, .union 140 1804),
  (21, .union 141 1792),
  (13, .union 142 1804),
  (2, .union 195 1804),
  (2, .score 0),
  (2, .score 1),
  (4, .score 2),
  (4, .score 6),
  (4, .score 7),
  (6, .score 8),
  (259, .known 2047),
  (192, .known 2046),
  (192, .known 2045)
]
def elevenTwoProof9 : ShapeUnsat 11 elevenTwoShape9 [] := .leaf elevenTwoCombo9 (by decide +kernel)

def elevenTwoShape11 : OmissionShape := [(1,0), (1,0), (2,0), (3,0), (3,1)]
private def elevenTwoCombo11 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 10),
  (35, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof11 : ShapeUnsat 11 elevenTwoShape11 [] := .leaf elevenTwoCombo11 (by decide +kernel)

def elevenTwoShape12 : OmissionShape := [(1,0), (1,0), (2,0), (3,0), (4,0)]
private def elevenTwoCombo12 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof12 : ShapeUnsat 11 elevenTwoShape12 [] := .leaf elevenTwoCombo12 (by decide +kernel)

def elevenTwoShape13 : OmissionShape := [(1,0), (1,0), (2,0), (3,4)]
private def elevenTwoCombo13 : ShapeLPCombo 11 := [
  (110, .union 13 385),
  (110, .union 13 769),
  (110, .union 13 1537),
  (56, .union 13 1664),
  (110, .union 14 770),
  (110, .union 14 1154),
  (110, .union 14 1538),
  (56, .union 14 1664),
  (116, .union 15 642),
  (12, .union 15 1155),
  (126, .union 15 1408),
  (34, .union 15 1538),
  (104, .union 131 1037),
  (199, .union 131 1038),
  (42, .union 140 386),
  (225, .union 140 515),
  (50, .union 140 642),
  (60, .union 142 524),
  (108, .union 142 780),
  (30, .union 142 1548),
  (144, .union 259 524),
  (110, .union 259 525),
  (48, .union 259 1153),
  (132, .union 268 1027),
  (185, .union 268 1153),
  (106, .union 269 526),
  (92, .union 269 1281),
  (48, .union 270 515),
  (48, .union 270 1027),
  (102, .union 270 1036),
  (10, .union 385 770),
  (54, .union 385 1282),
  (58, .union 385 1537),
  (140, .union 386 1281),
  (50, .union 386 1664),
  (30, .union 515 896),
  (112, .union 524 1282),
  (88, .union 525 1538),
  (68, .union 526 643),
  (24, .union 526 896),
  (90, .union 641 770),
  (90, .union 641 771),
  (52, .union 641 1036),
  (66, .union 642 1282),
  (22, .union 643 770),
  (108, .union 652 896),
  (122, .union 769 1027),
  (163, .union 1036 1792),
  (94, .union 1037 1154),
  (28, .union 1154 1537),
  (78, .union 1155 1548),
  (36, .union 1408 1537),
  (20, .score 0),
  (20, .score 1),
  (38, .score 2),
  (30, .score 7),
  (30, .score 8),
  (30, .score 9),
  (30, .score 10),
  (2185, .known 2047),
  (1565, .known 2046),
  (1565, .known 2045)
]
def elevenTwoProof13 : ShapeUnsat 11 elevenTwoShape13 [] := .leaf elevenTwoCombo13 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
