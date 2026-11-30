import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape9 : OmissionShape := [(1,0), (2,0), (2,0), (4,2)]
private def elevenOneCombo9 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof9 : ShapeUnsat 11 elevenOneShape9 [] := .leaf elevenOneCombo9 (by decide +kernel)

def elevenOneShape10 : OmissionShape := [(1,0), (2,0), (2,0), (5,1)]
private def elevenOneCombo10 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 5),
  (2, .score 10),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof10 : ShapeUnsat 11 elevenOneShape10 [] := .leaf elevenOneCombo10 (by decide +kernel)

def elevenOneShape11 : OmissionShape := [(1,0), (2,0), (2,0), (6,0)]
private def elevenOneCombo11 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 5),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof11 : ShapeUnsat 11 elevenOneShape11 [] := .leaf elevenOneCombo11 (by decide +kernel)

def elevenOneShape12 : OmissionShape := [(1,0), (2,0), (2,1), (2,3)]
private def elevenOneCombo12 : ShapeLPCombo 11 := [
  (386, .union 7 312),
  (161, .union 7 1080),
  (112, .union 7 1281),
  (92, .union 56 263),
  (301, .union 56 518),
  (279, .union 56 1030),
  (248, .union 57 262),
  (40, .union 57 519),
  (122, .union 57 1031),
  (136, .union 57 1281),
  (285, .union 262 1792),
  (91, .union 263 519),
  (186, .union 263 1537),
  (21, .union 518 769),
  (162, .union 518 1281),
  (50, .union 518 1793),
  (126, .union 519 545),
  (112, .union 519 1030),
  (142, .union 769 1030),
  (247, .union 769 1031),
  (225, .union 1080 1537),
  (30, .score 0),
  (60, .score 1),
  (89, .score 5),
  (48, .score 8),
  (48, .score 9),
  (48, .score 10),
  (3553, .known 2047),
  (2600, .known 2046)
]
def elevenOneProof12 : ShapeUnsat 11 elevenOneShape12 [] := .leaf elevenOneCombo12 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
