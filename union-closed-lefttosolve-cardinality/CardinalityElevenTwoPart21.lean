import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape91 : OmissionShape := [(1,0), (1,2), (2,1), (2,2)]
private def elevenTwoCombo91 : ShapeLPCombo 11 := [
  (2, .union 13 117),
  (8, .union 13 1136),
  (19, .union 13 1921),
  (28, .union 14 113),
  (10, .union 14 120),
  (2, .union 14 1029),
  (4, .union 14 1136),
  (7, .union 15 69),
  (7, .union 15 113),
  (7, .union 15 116),
  (5, .union 15 121),
  (2, .union 15 517),
  (5, .union 15 1920),
  (7, .union 73 1544),
  (19, .union 112 1029),
  (11, .union 112 1540),
  (16, .union 112 1920),
  (8, .union 116 1036),
  (11, .union 116 1136),
  (2, .union 117 526),
  (17, .union 120 1920),
  (4, .union 517 1033),
  (18, .union 517 1928),
  (4, .union 521 577),
  (5, .union 521 1921),
  (16, .union 521 1924),
  (4, .union 524 1036),
  (15, .union 524 1537),
  (7, .union 526 1036),
  (11, .union 526 1038),
  (18, .union 624 1033),
  (5, .union 624 1537),
  (4, .union 1029 1540),
  (3, .union 1033 1537),
  (8, .union 1038 1920),
  (1, .union 1038 1924),
  (4, .union 1089 1544),
  (4, .union 1544 1921),
  (2, .score 0),
  (3, .score 2),
  (3, .score 3),
  (6, .score 6),
  (4, .score 9),
  (4, .score 10),
  (247, .known 2047),
  (177, .known 2046),
  (225, .known 2045)
]
def elevenTwoProof91 : ShapeUnsat 11 elevenTwoShape91 [] := .leaf elevenTwoCombo91 (by decide +kernel)

def elevenTwoShape92 : OmissionShape := [(1,0), (1,2), (2,1), (3,1)]
private def elevenTwoCombo92 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 6),
  (1, .score 10),
  (36, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof92 : ShapeUnsat 11 elevenTwoShape92 [] := .leaf elevenTwoCombo92 (by decide +kernel)

def elevenTwoShape93 : OmissionShape := [(1,0), (1,2), (2,1), (4,0)]
private def elevenTwoCombo93 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 6),
  (1, .score 7),
  (36, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof93 : ShapeUnsat 11 elevenTwoShape93 [] := .leaf elevenTwoCombo93 (by decide +kernel)

def elevenTwoShape94 : OmissionShape := [(1,0), (1,2), (2,2), (3,0)]
private def elevenTwoCombo94 : ShapeLPCombo 11 := [
  (6, .score 2),
  (6, .score 3),
  (6, .score 6),
  (6, .score 7),
  (8, .score 8),
  (346, .known 2047),
  (308, .known 2046),
  (315, .known 2045)
]
def elevenTwoProof94 : ShapeUnsat 11 elevenTwoShape94 [] := .leaf elevenTwoCombo94 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
