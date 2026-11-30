import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape152 : OmissionShape := [(1,2), (2,1), (2,3)]
private def elevenOneCombo152 : ShapeLPCombo 11 := [
  (4, .union 7 770),
  (34, .union 7 1080),
  (14, .union 7 1540),
  (19, .union 56 770),
  (9, .union 56 1792),
  (33, .union 56 1984),
  (17, .union 58 60),
  (5, .union 58 770),
  (10, .union 58 1540),
  (3, .union 60 262),
  (11, .union 60 518),
  (21, .union 262 1538),
  (27, .union 263 312),
  (12, .union 312 1284),
  (4, .union 518 1080),
  (9, .union 518 1538),
  (27, .union 519 568),
  (12, .union 568 1792),
  (2, .union 770 772),
  (20, .union 772 1282),
  (5, .union 772 1312),
  (2, .union 772 1540),
  (13, .union 1031 1284),
  (14, .union 1031 1792),
  (9, .union 1282 1984),
  (5, .union 1284 1568),
  (4, .union 1540 1984),
  (5, .score 1),
  (5, .score 2),
  (8, .score 5),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (327, .known 2047),
  (297, .known 2046)
]
def elevenOneProof152 : ShapeUnsat 11 elevenOneShape152 [] := .leaf elevenOneCombo152 (by decide +kernel)

def elevenOneShape153 : OmissionShape := [(1,2), (2,1), (3,2)]
private def elevenOneCombo153 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof153 : ShapeUnsat 11 elevenOneShape153 [] := .leaf elevenOneCombo153 (by decide +kernel)

def elevenOneShape154 : OmissionShape := [(1,2), (2,1), (4,1)]
private def elevenOneCombo154 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof154 : ShapeUnsat 11 elevenOneShape154 [] := .leaf elevenOneCombo154 (by decide +kernel)

def elevenOneShape155 : OmissionShape := [(1,2), (2,1), (5,0)]
private def elevenOneCombo155 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof155 : ShapeUnsat 11 elevenOneShape155 [] := .leaf elevenOneCombo155 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
