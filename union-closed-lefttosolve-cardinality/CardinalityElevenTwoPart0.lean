import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape0 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (2,0), (2,1)]
private def elevenTwoCombo0 : ShapeLPCombo 11 := [
  (2, .union 13 195),
  (19, .union 13 241),
  (9, .union 13 1795),
  (13, .union 13 1840),
  (19, .union 14 242),
  (16, .union 14 1216),
  (8, .union 14 1840),
  (1, .union 15 49),
  (1, .union 15 1027),
  (16, .union 15 1072),
  (18, .union 15 1794),
  (19, .union 49 206),
  (5, .union 49 1036),
  (2, .union 49 1795),
  (15, .union 49 1804),
  (19, .union 50 205),
  (19, .union 50 1793),
  (5, .union 50 1804),
  (2, .union 51 194),
  (9, .union 51 204),
  (6, .union 51 1793),
  (20, .union 51 1984),
  (16, .union 60 194),
  (10, .union 60 195),
  (7, .union 60 204),
  (16, .union 61 193),
  (3, .union 61 195),
  (11, .union 62 195),
  (8, .union 62 1794),
  (11, .union 193 1036),
  (1, .union 193 1072),
  (1, .union 193 1793),
  (13, .union 193 1795),
  (18, .union 194 1027),
  (5, .union 194 1793),
  (1, .union 194 1794),
  (10, .union 195 1794),
  (17, .union 204 1792),
  (26, .union 240 1792),
  (6, .union 240 1793),
  (2, .score 0),
  (2, .score 1),
  (4, .score 2),
  (4, .score 4),
  (4, .score 6),
  (5, .score 10),
  (223, .known 2047),
  (167, .known 2046),
  (167, .known 2045)
]
def elevenTwoProof0 : ShapeUnsat 11 elevenTwoShape0 [] := .leaf elevenTwoCombo0 (by decide +kernel)

def elevenTwoShape1 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (2,0), (3,0)]
private def elevenTwoCombo1 : ShapeLPCombo 11 := [
  (14, .union 13 50),
  (1, .union 13 194),
  (24, .union 13 240),
  (2, .union 13 1792),
  (6, .union 13 1794),
  (13, .union 14 193),
  (1, .union 14 1792),
  (18, .union 14 1793),
  (15, .union 14 1795),
  (23, .union 15 240),
  (8, .union 15 1792),
  (12, .union 49 194),
  (35, .union 49 1794),
  (14, .union 50 204),
  (10, .union 50 1793),
  (10, .union 50 1804),
  (32, .union 51 204),
  (12, .union 60 193),
  (21, .union 60 194),
  (13, .union 60 1792),
  (22, .union 193 1804),
  (13, .union 194 1793),
  (1, .union 194 1804),
  (32, .union 195 1792),
  (3, .score 0),
  (3, .score 1),
  (4, .score 2),
  (4, .score 4),
  (4, .score 6),
  (6, .score 8),
  (265, .known 2047),
  (179, .known 2046),
  (181, .known 2045)
]
def elevenTwoProof1 : ShapeUnsat 11 elevenTwoShape1 [] := .leaf elevenTwoCombo1 (by decide +kernel)

def elevenTwoShape3 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (3,2)]
private def elevenTwoCombo3 : ShapeLPCombo 11 := [
  (5, .score 0),
  (26, .score 1),
  (74, .score 2),
  (74, .score 4),
  (77, .score 9),
  (77, .score 10),
  (3656, .known 2047),
  (3226, .known 2046),
  (2786, .known 2045)
]
def elevenTwoProof3 : ShapeUnsat 11 elevenTwoShape3 [] := .leaf elevenTwoCombo3 (by decide +kernel)

def elevenTwoShape4 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (4,1)]
private def elevenTwoCombo4 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 4),
  (1, .score 10),
  (40, .known 2047),
  (28, .known 2046),
  (28, .known 2045)
]
def elevenTwoProof4 : ShapeUnsat 11 elevenTwoShape4 [] := .leaf elevenTwoCombo4 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
