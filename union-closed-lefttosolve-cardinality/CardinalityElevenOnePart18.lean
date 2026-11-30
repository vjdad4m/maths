import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape81 : OmissionShape := [(1,0), (5,0), (5,0)]
private def elevenOneCombo81 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof81 : ShapeUnsat 11 elevenOneShape81 [] := .leaf elevenOneCombo81 (by decide +kernel)

def elevenOneShape88 : OmissionShape := [(1,1), (2,0), (2,0), (2,0), (2,1)]
private def elevenOneCombo88 : ShapeLPCombo 11 := [
  (3, .union 14 195),
  (30, .union 14 1804),
  (4, .union 14 1840),
  (42, .union 15 240),
  (36, .union 50 204),
  (3, .union 51 60),
  (13, .union 51 204),
  (3, .union 51 240),
  (24, .union 51 1072),
  (4, .union 60 194),
  (16, .union 60 195),
  (24, .union 60 1840),
  (22, .union 60 1984),
  (25, .union 194 1792),
  (7, .union 194 1984),
  (12, .union 195 252),
  (12, .union 195 1792),
  (19, .union 204 1216),
  (2, .union 204 1840),
  (6, .union 240 1216),
  (19, .union 240 1792),
  (24, .union 252 1036),
  (7, .score 1),
  (4, .score 2),
  (4, .score 4),
  (4, .score 6),
  (9, .score 10),
  (326, .known 2047),
  (296, .known 2046)
]
def elevenOneProof88 : ShapeUnsat 11 elevenOneShape88 [] := .leaf elevenOneCombo88 (by decide +kernel)

def elevenOneShape89 : OmissionShape := [(1,1), (2,0), (2,0), (2,0), (3,0)]
private def elevenOneCombo89 : ShapeLPCombo 11 := [
  (14, .score 1),
  (7, .score 2),
  (7, .score 4),
  (7, .score 6),
  (10, .score 8),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof89 : ShapeUnsat 11 elevenOneShape89 [] := .leaf elevenOneCombo89 (by decide +kernel)

def elevenOneShape90 : OmissionShape := [(1,1), (2,0), (2,0), (2,3)]
private def elevenOneCombo90 : ShapeLPCombo 11 := [
  (6, .union 14 304),
  (24, .union 14 1072),
  (19, .union 15 572),
  (16, .union 15 780),
  (12, .union 50 268),
  (3, .union 50 1036),
  (15, .union 50 1328),
  (20, .union 51 268),
  (15, .union 51 316),
  (29, .union 60 515),
  (30, .union 60 1027),
  (1, .union 60 1539),
  (11, .union 259 560),
  (19, .union 259 1036),
  (13, .union 268 1584),
  (5, .union 268 1984),
  (18, .union 304 524),
  (26, .union 304 1548),
  (1, .union 316 526),
  (12, .union 316 1072),
  (2, .union 515 560),
  (5, .union 524 1072),
  (14, .union 524 1292),
  (13, .union 524 1584),
  (14, .union 560 1792),
  (24, .union 560 1984),
  (1, .union 562 816),
  (1, .union 572 816),
  (9, .union 572 1792),
  (10, .union 780 1328),
  (24, .union 816 1036),
  (4, .union 1036 1538),
  (8, .union 1072 1292),
  (3, .union 1282 1292),
  (7, .score 1),
  (4, .score 2),
  (4, .score 4),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (287, .known 2047),
  (260, .known 2046)
]
def elevenOneProof90 : ShapeUnsat 11 elevenOneShape90 [] := .leaf elevenOneCombo90 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
