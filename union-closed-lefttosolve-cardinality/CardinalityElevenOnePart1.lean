import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape4 : OmissionShape := [(1,0), (2,0), (2,0), (2,1), (2,1)]
private def elevenOneCombo4 : ShapeLPCombo 11 := [
  (25, .union 7 152),
  (5, .union 7 153),
  (25, .union 7 1048),
  (16, .union 7 1816),
  (25, .union 25 134),
  (5, .union 25 135),
  (30, .union 25 230),
  (11, .union 25 1030),
  (28, .union 30 224),
  (28, .union 30 1793),
  (38, .union 31 1792),
  (14, .union 224 1030),
  (2, .union 224 1049),
  (9, .union 224 1792),
  (14, .union 224 1816),
  (5, .union 225 1031),
  (3, .union 225 1049),
  (20, .union 225 1792),
  (30, .union 225 1793),
  (3, .score 0),
  (6, .score 1),
  (6, .score 3),
  (9, .score 7),
  (9, .score 10),
  (359, .known 2047),
  (274, .known 2046)
]
def elevenOneProof4 : ShapeUnsat 11 elevenOneShape4 [] := .leaf elevenOneCombo4 (by decide +kernel)

def elevenOneShape5 : OmissionShape := [(1,0), (2,0), (2,0), (2,1), (3,0)]
private def elevenOneCombo5 : ShapeLPCombo 11 := [
  (10, .score 1),
  (10, .score 3),
  (14, .score 7),
  (10, .score 8),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof5 : ShapeUnsat 11 elevenOneShape5 [] := .leaf elevenOneCombo5 (by decide +kernel)

def elevenOneShape7 : OmissionShape := [(1,0), (2,0), (2,0), (3,0), (3,0)]
private def elevenOneCombo7 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 5),
  (1, .score 8),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof7 : ShapeUnsat 11 elevenOneShape7 [] := .leaf elevenOneCombo7 (by decide +kernel)

def elevenOneShape8 : OmissionShape := [(1,0), (2,0), (2,0), (3,3)]
private def elevenOneCombo8 : ShapeLPCombo 11 := [
  (21, .union 7 536),
  (9, .union 7 537),
  (22, .union 7 1281),
  (12, .union 7 1537),
  (22, .union 25 519),
  (19, .union 25 769),
  (22, .union 25 1537),
  (21, .union 30 262),
  (9, .union 30 1030),
  (2, .union 30 1281),
  (2, .union 262 280),
  (15, .union 262 281),
  (2, .union 262 519),
  (31, .union 263 280),
  (3, .union 280 537),
  (3, .union 280 1281),
  (7, .union 281 519),
  (9, .union 281 1048),
  (19, .union 518 536),
  (21, .union 518 769),
  (5, .union 537 1030),
  (14, .union 537 2016),
  (21, .union 1030 1049),
  (5, .union 1030 1537),
  (31, .union 1031 1048),
  (10, .union 1049 1281),
  (2, .union 1281 2016),
  (2, .score 0),
  (7, .score 1),
  (7, .score 3),
  (5, .score 8),
  (5, .score 9),
  (5, .score 10),
  (340, .known 2047),
  (273, .known 2046)
]
def elevenOneProof8 : ShapeUnsat 11 elevenOneShape8 [] := .leaf elevenOneCombo8 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
