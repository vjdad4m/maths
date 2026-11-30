import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape105 : OmissionShape := [(1,0), (1,3), (2,0), (3,1)]
private def elevenTwoCombo105 : ShapeLPCombo 11 := [
  (27, .union 13 1921),
  (3, .union 21 108),
  (6, .union 21 1120),
  (18, .union 21 1920),
  (27, .union 25 100),
  (20, .union 28 97),
  (2, .union 29 1029),
  (2, .union 30 97),
  (21, .union 30 104),
  (4, .union 97 120),
  (8, .union 97 1921),
  (13, .union 97 1936),
  (13, .union 100 1920),
  (5, .union 101 104),
  (5, .union 101 113),
  (3, .union 101 1029),
  (2, .union 101 1041),
  (14, .union 101 1936),
  (3, .union 104 1120),
  (7, .union 104 1924),
  (5, .union 104 2016),
  (5, .union 105 1033),
  (23, .union 105 1920),
  (1, .union 108 112),
  (15, .union 108 120),
  (3, .union 112 1041),
  (9, .union 112 1120),
  (27, .union 112 1928),
  (3, .union 113 1921),
  (20, .union 113 1924),
  (19, .union 116 2016),
  (2, .score 0),
  (3, .score 2),
  (3, .score 3),
  (3, .score 4),
  (4, .score 5),
  (6, .score 10),
  (246, .known 2047),
  (175, .known 2046),
  (223, .known 2045)
]
def elevenTwoProof105 : ShapeUnsat 11 elevenTwoShape105 [] := .leaf elevenTwoCombo105 (by decide +kernel)

def elevenTwoShape106 : OmissionShape := [(1,0), (1,3), (2,0), (4,0)]
private def elevenTwoCombo106 : ShapeLPCombo 11 := [
  (3, .score 0),
  (5, .score 2),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (10, .score 7),
  (362, .known 2047),
  (275, .known 2046),
  (330, .known 2045)
]
def elevenTwoProof106 : ShapeUnsat 11 elevenTwoShape106 [] := .leaf elevenTwoCombo106 (by decide +kernel)

def elevenTwoShape107 : OmissionShape := [(1,0), (1,3), (2,1), (2,1)]
private def elevenTwoCombo107 : ShapeLPCombo 11 := [
  (8, .union 13 133),
  (5, .union 13 228),
  (8, .union 13 1033),
  (13, .union 13 1800),
  (8, .union 21 137),
  (10, .union 21 225),
  (1, .union 21 232),
  (11, .union 21 1800),
  (10, .union 21 1808),
  (9, .union 25 225),
  (20, .union 25 229),
  (10, .union 25 1808),
  (10, .union 28 228),
  (4, .union 28 241),
  (9, .union 28 1793),
  (9, .union 29 225),
  (12, .union 29 1041),
  (8, .union 30 133),
  (1, .union 30 225),
  (17, .union 30 1029),
  (9, .union 137 1809),
  (20, .union 145 1792),
  (9, .union 224 1041),
  (16, .union 224 1793),
  (17, .union 224 1801),
  (17, .union 225 1809),
  (9, .union 228 1808),
  (1, .union 232 241),
  (1, .union 232 1792),
  (21, .union 232 1796),
  (8, .union 240 1033),
  (21, .union 240 1792),
  (21, .union 241 1793),
  (3, .union 1796 1801),
  (1, .score 0),
  (3, .score 2),
  (3, .score 3),
  (2, .score 4),
  (6, .score 7),
  (6, .score 10),
  (225, .known 2047),
  (192, .known 2046),
  (205, .known 2045)
]
def elevenTwoProof107 : ShapeUnsat 11 elevenTwoShape107 [] := .leaf elevenTwoCombo107 (by decide +kernel)

def elevenTwoShape108 : OmissionShape := [(1,0), (1,3), (2,1), (3,0)]
private def elevenTwoCombo108 : ShapeLPCombo 11 := [
  (9, .union 13 1792),
  (25, .union 13 1808),
  (3, .union 13 1809),
  (17, .union 21 225),
  (9, .union 21 233),
  (9, .union 21 1793),
  (1, .union 21 1801),
  (1, .union 21 1920),
  (8, .union 25 137),
  (17, .union 25 225),
  (9, .union 25 1792),
  (3, .union 25 1796),
  (4, .union 28 225),
  (3, .union 28 1792),
  (13, .union 28 1793),
  (4, .union 29 133),
  (13, .union 29 1796),
  (12, .union 30 233),
  (7, .union 30 1793),
  (4, .union 30 1808),
  (13, .union 133 1796),
  (9, .union 137 1797),
  (17, .union 145 1793),
  (13, .union 224 1797),
  (29, .union 224 1800),
  (4, .union 225 1793),
  (5, .union 225 1797),
  (24, .union 228 1801),
  (24, .union 232 1809),
  (24, .union 240 1792),
  (2, .union 1801 1920),
  (1, .score 0),
  (3, .score 2),
  (3, .score 3),
  (3, .score 4),
  (6, .score 7),
  (5, .score 8),
  (231, .known 2047),
  (198, .known 2046),
  (210, .known 2045)
]
def elevenTwoProof108 : ShapeUnsat 11 elevenTwoShape108 [] := .leaf elevenTwoCombo108 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
