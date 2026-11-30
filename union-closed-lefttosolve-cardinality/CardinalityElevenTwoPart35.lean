import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape163 : OmissionShape := [(1,1), (1,3), (4,1)]
private def elevenTwoCombo163 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof163 : ShapeUnsat 11 elevenTwoShape163 [] := .leaf elevenTwoCombo163 (by decide +kernel)

def elevenTwoShape164 : OmissionShape := [(1,1), (1,3), (5,0)]
private def elevenTwoCombo164 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof164 : ShapeUnsat 11 elevenTwoShape164 [] := .leaf elevenTwoCombo164 (by decide +kernel)

def elevenTwoShape167 : OmissionShape := [(1,1), (1,4), (3,1)]
private def elevenTwoCombo167 : ShapeLPCombo 11 := [
  (7, .union 11 83),
  (3, .union 11 112),
  (5, .union 11 1027),
  (18, .union 11 1920),
  (13, .union 19 104),
  (6, .union 19 1928),
  (14, .union 19 1952),
  (5, .union 26 56),
  (4, .union 26 74),
  (2, .union 26 99),
  (6, .union 26 1048),
  (5, .union 27 35),
  (8, .union 27 120),
  (5, .union 27 1072),
  (4, .union 35 1104),
  (23, .union 35 1928),
  (10, .union 42 82),
  (5, .union 42 104),
  (3, .union 43 56),
  (8, .union 43 104),
  (5, .union 43 1120),
  (16, .union 51 1984),
  (11, .union 56 74),
  (8, .union 56 75),
  (6, .union 56 82),
  (3, .union 67 112),
  (29, .union 67 1920),
  (1, .union 74 1992),
  (10, .union 75 120),
  (5, .union 83 112),
  (6, .union 83 1096),
  (8, .union 88 98),
  (26, .union 88 1936),
  (5, .union 98 112),
  (2, .union 98 1104),
  (14, .union 99 1952),
  (1, .union 99 1992),
  (5, .union 104 1064),
  (2, .union 104 2000),
  (3, .union 112 1936),
  (13, .union 112 1984),
  (5, .score 1),
  (2, .score 3),
  (2, .score 4),
  (3, .score 5),
  (2, .score 6),
  (6, .score 10),
  (230, .known 2047),
  (209, .known 2046),
  (209, .known 2043)
]
def elevenTwoProof167 : ShapeUnsat 11 elevenTwoShape167 [] := .leaf elevenTwoCombo167 (by decide +kernel)

def elevenTwoShape168 : OmissionShape := [(1,1), (1,4), (4,0)]
private def elevenTwoCombo168 : ShapeLPCombo 11 := [
  (9, .union 11 50),
  (19, .union 11 124),
  (2, .union 11 1928),
  (2, .union 11 1968),
  (8, .union 19 75),
  (9, .union 19 112),
  (15, .union 19 1920),
  (7, .union 26 74),
  (8, .union 26 1936),
  (3, .union 27 67),
  (1, .union 27 98),
  (1, .union 27 112),
  (10, .union 27 1984),
  (7, .union 35 75),
  (2, .union 35 120),
  (23, .union 35 1920),
  (5, .union 42 56),
  (11, .union 42 112),
  (16, .union 43 1936),
  (1, .union 43 1960),
  (2, .union 50 74),
  (5, .union 50 82),
  (13, .union 51 1984),
  (4, .union 51 2016),
  (23, .union 56 67),
  (5, .union 56 82),
  (6, .union 67 1984),
  (4, .union 74 104),
  (3, .union 74 112),
  (1, .union 75 1992),
  (4, .union 82 1936),
  (15, .union 83 1952),
  (16, .union 88 99),
  (16, .union 88 1952),
  (15, .union 98 120),
  (2, .union 99 1922),
  (28, .union 104 1928),
  (2, .union 104 1960),
  (9, .union 112 1920),
  (5, .score 1),
  (2, .score 3),
  (3, .score 4),
  (2, .score 5),
  (2, .score 6),
  (6, .score 7),
  (230, .known 2047),
  (209, .known 2046),
  (209, .known 2043)
]
def elevenTwoProof168 : ShapeUnsat 11 elevenTwoShape168 [] := .leaf elevenTwoCombo168 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
