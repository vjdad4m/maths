import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape13 : OmissionShape := [(1,0), (2,0), (2,1), (3,2)]
private def elevenOneCombo13 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 5),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof13 : ShapeUnsat 11 elevenOneShape13 [] := .leaf elevenOneCombo13 (by decide +kernel)

def elevenOneShape14 : OmissionShape := [(1,0), (2,0), (2,1), (4,1)]
private def elevenOneCombo14 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof14 : ShapeUnsat 11 elevenOneShape14 [] := .leaf elevenOneCombo14 (by decide +kernel)

def elevenOneShape15 : OmissionShape := [(1,0), (2,0), (2,1), (5,0)]
private def elevenOneCombo15 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof15 : ShapeUnsat 11 elevenOneShape15 [] := .leaf elevenOneCombo15 (by decide +kernel)

def elevenOneShape16 : OmissionShape := [(1,0), (2,0), (2,2), (2,2)]
private def elevenOneCombo16 : ShapeLPCombo 11 := [
  (8, .union 7 120),
  (25, .union 7 1057),
  (40, .union 7 1920),
  (8, .union 38 121),
  (27, .union 38 577),
  (9, .union 38 1920),
  (17, .union 39 518),
  (18, .union 39 1089),
  (23, .union 70 1537),
  (21, .union 70 1921),
  (24, .union 71 120),
  (12, .union 71 1030),
  (27, .union 97 519),
  (7, .union 120 545),
  (11, .union 120 1030),
  (4, .union 121 518),
  (22, .union 121 1030),
  (24, .union 518 1031),
  (8, .union 519 545),
  (13, .union 545 1921),
  (10, .union 1031 1089),
  (1, .union 1031 1537),
  (3, .union 1057 1537),
  (2, .score 0),
  (5, .score 1),
  (6, .score 5),
  (6, .score 6),
  (6, .score 9),
  (6, .score 10),
  (340, .known 2047),
  (268, .known 2046)
]
def elevenOneProof16 : ShapeUnsat 11 elevenOneShape16 [] := .leaf elevenOneCombo16 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
