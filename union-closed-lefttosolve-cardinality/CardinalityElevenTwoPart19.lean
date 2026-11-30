import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape83 : OmissionShape := [(1,0), (1,1), (7,1)]
private def elevenTwoCombo83 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof83 : ShapeUnsat 11 elevenTwoShape83 [] := .leaf elevenTwoCombo83 (by decide +kernel)

def elevenTwoShape84 : OmissionShape := [(1,0), (1,1), (8,0)]
private def elevenTwoCombo84 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 3),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof84 : ShapeUnsat 11 elevenTwoShape84 [] := .leaf elevenTwoCombo84 (by decide +kernel)

def elevenTwoShape85 : OmissionShape := [(1,0), (1,2), (2,0), (2,0), (2,1)]
private def elevenTwoCombo85 : ShapeLPCombo 11 := [
  (9, .union 13 1033),
  (21, .union 13 1840),
  (32, .union 14 240),
  (9, .union 14 1792),
  (2, .union 15 57),
  (2, .union 15 193),
  (7, .union 15 240),
  (12, .union 15 1792),
  (13, .union 15 1793),
  (20, .union 49 197),
  (14, .union 49 1216),
  (4, .union 49 1217),
  (9, .union 49 1800),
  (30, .union 52 201),
  (2, .union 52 1792),
  (23, .union 53 200),
  (28, .union 56 196),
  (2, .union 56 1072),
  (2, .union 56 1216),
  (7, .union 56 1792),
  (3, .union 56 1793),
  (3, .union 57 196),
  (3, .union 57 197),
  (7, .union 57 1033),
  (22, .union 57 1793),
  (5, .union 193 1072),
  (18, .union 193 1796),
  (22, .union 193 1800),
  (11, .union 200 1072),
  (2, .union 200 1216),
  (7, .union 200 1792),
  (6, .union 201 1792),
  (2, .score 0),
  (4, .score 2),
  (2, .score 3),
  (4, .score 4),
  (4, .score 6),
  (6, .score 10),
  (233, .known 2047),
  (177, .known 2046),
  (212, .known 2045)
]
def elevenTwoProof85 : ShapeUnsat 11 elevenTwoShape85 [] := .leaf elevenTwoCombo85 (by decide +kernel)

def elevenTwoShape86 : OmissionShape := [(1,0), (1,2), (2,0), (2,0), (3,0)]
private def elevenTwoCombo86 : ShapeLPCombo 11 := [
  (8, .union 13 1792),
  (8, .union 13 1793),
  (2, .union 14 1792),
  (18, .union 14 1840),
  (11, .union 14 1984),
  (18, .union 15 49),
  (27, .union 49 1984),
  (32, .union 52 1793),
  (14, .union 53 240),
  (6, .union 53 1800),
  (13, .union 56 193),
  (19, .union 56 1796),
  (20, .union 57 1792),
  (14, .union 193 1796),
  (7, .union 193 1800),
  (10, .union 193 1841),
  (3, .union 196 201),
  (28, .union 196 1840),
  (18, .union 197 1792),
  (16, .union 200 1793),
  (15, .union 200 1841),
  (11, .union 201 1792),
  (4, .union 201 1796),
  (23, .union 240 1800),
  (2, .union 240 1984),
  (2, .union 1796 1984),
  (2, .union 1800 1984),
  (2, .score 0),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (4, .score 6),
  (4, .score 8),
  (238, .known 2047),
  (174, .known 2046),
  (216, .known 2045)
]
def elevenTwoProof86 : ShapeUnsat 11 elevenTwoShape86 [] := .leaf elevenTwoCombo86 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
