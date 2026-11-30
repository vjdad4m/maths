import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape179 : OmissionShape := [(1,3), (2,1), (2,2)]
private def elevenOneCombo179 : ShapeLPCombo 11 := [
  (5, .union 14 70),
  (10, .union 14 112),
  (20, .union 14 1920),
  (17, .union 15 112),
  (17, .union 15 114),
  (6, .union 15 522),
  (1, .union 15 1030),
  (10, .union 112 1034),
  (25, .union 112 1544),
  (22, .union 114 518),
  (21, .union 116 1036),
  (16, .union 116 1538),
  (2, .union 116 1924),
  (12, .union 120 522),
  (13, .union 120 524),
  (9, .union 120 624),
  (5, .union 120 1540),
  (2, .union 518 522),
  (6, .union 518 624),
  (10, .union 522 1540),
  (17, .union 524 624),
  (9, .union 1030 1538),
  (20, .union 1030 1924),
  (20, .union 1034 1920),
  (9, .union 1036 1540),
  (24, .union 1136 1920),
  (8, .union 1136 1924),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (8, .score 6),
  (5, .score 9),
  (5, .score 10),
  (331, .known 2047),
  (301, .known 2046)
]
def elevenOneProof179 : ShapeUnsat 11 elevenOneShape179 [] := .leaf elevenOneCombo179 (by decide +kernel)

def elevenOneShape180 : OmissionShape := [(1,3), (2,1), (3,1)]
private def elevenOneCombo180 : ShapeLPCombo 11 := [
  (6, .score 1),
  (6, .score 2),
  (6, .score 3),
  (13, .score 6),
  (13, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof180 : ShapeUnsat 11 elevenOneShape180 [] := .leaf elevenOneCombo180 (by decide +kernel)

def elevenOneShape181 : OmissionShape := [(1,3), (2,1), (4,0)]
private def elevenOneCombo181 : ShapeLPCombo 11 := [
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (16, .score 6),
  (14, .score 7),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof181 : ShapeUnsat 11 elevenOneShape181 [] := .leaf elevenOneCombo181 (by decide +kernel)

def elevenOneShape182 : OmissionShape := [(1,3), (2,2), (3,0)]
private def elevenOneCombo182 : ShapeLPCombo 11 := [
  (13, .union 14 240),
  (30, .union 14 1804),
  (3, .union 15 134),
  (37, .union 15 1792),
  (11, .union 15 1856),
  (25, .union 70 1800),
  (25, .union 74 1796),
  (7, .union 76 200),
  (30, .union 76 1920),
  (4, .union 134 1792),
  (12, .union 134 1800),
  (5, .union 134 1856),
  (11, .union 138 240),
  (13, .union 138 1794),
  (15, .union 140 240),
  (23, .union 140 1796),
  (5, .union 194 1792),
  (18, .union 196 1800),
  (11, .union 200 1794),
  (7, .union 240 1796),
  (20, .union 244 1792),
  (14, .union 1794 1856),
  (5, .score 1),
  (3, .score 2),
  (3, .score 3),
  (6, .score 6),
  (6, .score 7),
  (8, .score 8),
  (330, .known 2047),
  (300, .known 2046)
]
def elevenOneProof182 : ShapeUnsat 11 elevenOneShape182 [] := .leaf elevenOneCombo182 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
