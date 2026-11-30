import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape156 : OmissionShape := [(1,2), (2,2), (2,2)]
private def elevenOneCombo156 : ShapeLPCombo 11 := [
  (4, .union 7 548),
  (25, .union 7 580),
  (10, .union 7 1092),
  (6, .union 7 1120),
  (6, .union 7 1568),
  (6, .union 7 1600),
  (8, .union 7 1924),
  (6, .union 38 578),
  (19, .union 38 1924),
  (26, .union 39 519),
  (1, .union 39 1030),
  (25, .union 70 124),
  (6, .union 71 98),
  (1, .union 71 519),
  (21, .union 71 1030),
  (6, .union 100 546),
  (19, .union 100 1540),
  (7, .union 120 548),
  (25, .union 120 1060),
  (6, .union 120 1090),
  (9, .union 120 1092),
  (6, .union 120 1538),
  (5, .union 124 1092),
  (25, .union 518 1920),
  (10, .union 548 1031),
  (4, .union 548 1920),
  (6, .union 608 1540),
  (3, .union 1030 1924),
  (18, .union 1031 1920),
  (6, .union 1058 1920),
  (6, .score 1),
  (3, .score 2),
  (6, .score 5),
  (6, .score 6),
  (6, .score 9),
  (6, .score 10),
  (338, .known 2047),
  (307, .known 2046)
]
def elevenOneProof156 : ShapeUnsat 11 elevenOneShape156 [] := .leaf elevenOneCombo156 (by decide +kernel)

def elevenOneShape157 : OmissionShape := [(1,2), (2,2), (3,1)]
private def elevenOneCombo157 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 5),
  (1, .score 6),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof157 : ShapeUnsat 11 elevenOneShape157 [] := .leaf elevenOneCombo157 (by decide +kernel)

def elevenOneShape158 : OmissionShape := [(1,2), (2,2), (4,0)]
private def elevenOneCombo158 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof158 : ShapeUnsat 11 elevenOneShape158 [] := .leaf elevenOneCombo158 (by decide +kernel)

def elevenOneShape159 : OmissionShape := [(1,2), (2,3), (3,0)]
private def elevenOneCombo159 : ShapeLPCombo 11 := [
  (20, .union 7 194),
  (1, .union 7 224),
  (16, .union 7 1824),
  (19, .union 7 1856),
  (25, .union 38 1920),
  (27, .union 39 1796),
  (8, .union 70 134),
  (16, .union 70 1794),
  (27, .union 71 1792),
  (25, .union 98 1856),
  (21, .union 100 162),
  (4, .union 100 1792),
  (16, .union 134 1796),
  (4, .union 162 1920),
  (25, .union 164 1792),
  (5, .union 194 1920),
  (25, .union 196 1824),
  (13, .union 224 1792),
  (10, .union 224 1920),
  (27, .union 248 1794),
  (3, .union 248 1824),
  (5, .score 1),
  (5, .score 2),
  (5, .score 5),
  (5, .score 6),
  (5, .score 7),
  (7, .score 8),
  (331, .known 2047),
  (301, .known 2046)
]
def elevenOneProof159 : ShapeUnsat 11 elevenOneShape159 [] := .leaf elevenOneCombo159 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
