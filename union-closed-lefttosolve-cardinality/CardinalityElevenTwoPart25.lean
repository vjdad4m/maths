import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape110 : OmissionShape := [(1,0), (1,3), (3,0), (3,0)]
private def elevenTwoCombo110 : ShapeLPCombo 11 := [
  (20, .union 13 228),
  (9, .union 13 1801),
  (20, .union 21 225),
  (9, .union 21 232),
  (4, .union 25 232),
  (16, .union 25 233),
  (3, .union 25 1792),
  (6, .union 25 1809),
  (16, .union 28 1792),
  (5, .union 29 1808),
  (3, .union 30 240),
  (15, .union 30 1793),
  (9, .union 224 1797),
  (27, .union 224 1800),
  (15, .union 224 1809),
  (18, .union 225 1796),
  (11, .union 225 1808),
  (5, .union 228 1800),
  (7, .union 228 1801),
  (14, .union 229 1793),
  (8, .union 229 1797),
  (2, .union 232 1792),
  (16, .union 232 1808),
  (6, .union 233 2016),
  (30, .union 240 1792),
  (22, .union 241 1793),
  (14, .union 1796 2016),
  (5, .union 1797 1801),
  (1, .score 0),
  (3, .score 2),
  (3, .score 3),
  (3, .score 4),
  (5, .score 5),
  (5, .score 8),
  (238, .known 2047),
  (187, .known 2046),
  (217, .known 2045)
]
def elevenTwoProof110 : ShapeUnsat 11 elevenTwoShape110 [] := .leaf elevenTwoCombo110 (by decide +kernel)

def elevenTwoShape111 : OmissionShape := [(1,0), (1,3), (3,3)]
private def elevenTwoCombo111 : ShapeLPCombo 11 := [
  (11, .union 13 769),
  (14, .union 13 1041),
  (3, .union 21 1033),
  (3, .union 21 1288),
  (19, .union 21 1540),
  (13, .union 25 261),
  (12, .union 25 1029),
  (7, .union 28 280),
  (12, .union 28 521),
  (12, .union 261 1036),
  (6, .union 265 1041),
  (19, .union 265 1284),
  (19, .union 268 1537),
  (13, .union 273 521),
  (7, .union 273 1033),
  (5, .union 273 1792),
  (7, .union 276 532),
  (12, .union 276 1552),
  (6, .union 280 1041),
  (2, .union 280 1288),
  (5, .union 280 1552),
  (4, .union 517 536),
  (15, .union 517 1033),
  (6, .union 517 1281),
  (12, .union 529 772),
  (13, .union 529 1029),
  (11, .union 532 769),
  (1, .union 532 1537),
  (15, .union 536 1288),
  (2, .union 769 1552),
  (7, .union 772 1792),
  (7, .union 784 1036),
  (5, .union 784 1537),
  (7, .union 784 1792),
  (19, .union 1048 1281),
  (19, .union 1296 1544),
  (2, .score 0),
  (3, .score 2),
  (3, .score 3),
  (3, .score 4),
  (3, .score 8),
  (3, .score 9),
  (3, .score 10),
  (240, .known 2047),
  (167, .known 2046),
  (218, .known 2045)
]
def elevenTwoProof111 : ShapeUnsat 11 elevenTwoShape111 [] := .leaf elevenTwoCombo111 (by decide +kernel)

def elevenTwoShape112 : OmissionShape := [(1,0), (1,3), (4,2)]
private def elevenTwoCombo112 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (37, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof112 : ShapeUnsat 11 elevenTwoShape112 [] := .leaf elevenTwoCombo112 (by decide +kernel)

def elevenTwoShape113 : OmissionShape := [(1,0), (1,3), (5,1)]
private def elevenTwoCombo113 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (38, .known 2047),
  (23, .known 2046),
  (35, .known 2045)
]
def elevenTwoProof113 : ShapeUnsat 11 elevenTwoShape113 [] := .leaf elevenTwoCombo113 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
