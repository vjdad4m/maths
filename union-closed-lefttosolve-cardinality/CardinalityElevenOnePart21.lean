import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape100 : OmissionShape := [(1,1), (2,0), (3,0), (4,0)]
private def elevenOneCombo100 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof100 : ShapeUnsat 11 elevenOneShape100 [] := .leaf elevenOneCombo100 (by decide +kernel)

def elevenOneShape101 : OmissionShape := [(1,1), (2,0), (3,4)]
private def elevenOneCombo101 : ShapeLPCombo 11 := [
  (2, .union 14 140),
  (16, .union 14 780),
  (16, .union 14 1548),
  (6, .union 131 896),
  (12, .union 131 1036),
  (16, .union 131 1292),
  (13, .union 140 1292),
  (15, .union 140 1548),
  (29, .union 140 1792),
  (1, .union 259 268),
  (32, .union 259 524),
  (2, .union 259 1292),
  (3, .union 268 642),
  (15, .union 268 896),
  (6, .union 268 1027),
  (3, .union 268 1154),
  (29, .union 268 1664),
  (28, .union 396 1027),
  (2, .union 396 1036),
  (6, .union 515 524),
  (29, .union 515 1036),
  (21, .union 524 1408),
  (15, .union 780 1036),
  (8, .union 896 1408),
  (8, .score 1),
  (5, .score 2),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (337, .known 2047),
  (307, .known 2046)
]
def elevenOneProof101 : ShapeUnsat 11 elevenOneShape101 [] := .leaf elevenOneCombo101 (by decide +kernel)

def elevenOneShape102 : OmissionShape := [(1,1), (2,0), (4,3)]
private def elevenOneCombo102 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof102 : ShapeUnsat 11 elevenOneShape102 [] := .leaf elevenOneCombo102 (by decide +kernel)

def elevenOneShape103 : OmissionShape := [(1,1), (2,0), (5,2)]
private def elevenOneCombo103 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 2),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof103 : ShapeUnsat 11 elevenOneShape103 [] := .leaf elevenOneCombo103 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
