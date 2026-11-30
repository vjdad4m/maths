import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape112 : OmissionShape := [(1,1), (2,1), (5,1)]
private def elevenOneCombo112 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof112 : ShapeUnsat 11 elevenOneShape112 [] := .leaf elevenOneCombo112 (by decide +kernel)

def elevenOneShape113 : OmissionShape := [(1,1), (2,1), (6,0)]
private def elevenOneCombo113 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof113 : ShapeUnsat 11 elevenOneShape113 [] := .leaf elevenOneCombo113 (by decide +kernel)

def elevenOneShape114 : OmissionShape := [(1,1), (2,2), (2,3)]
private def elevenOneCombo114 : ShapeLPCombo 11 := [
  (4, .union 19 259),
  (12, .union 19 784),
  (13, .union 19 1792),
  (19, .union 35 60),
  (2, .union 35 800),
  (4, .union 35 1027),
  (4, .union 35 1552),
  (28, .union 60 259),
  (20, .union 60 515),
  (7, .union 304 572),
  (2, .union 304 1084),
  (18, .union 304 1792),
  (1, .union 316 560),
  (6, .union 316 1027),
  (15, .union 316 1296),
  (11, .union 316 1568),
  (12, .union 515 1984),
  (7, .union 560 800),
  (3, .union 560 1282),
  (8, .union 560 1312),
  (7, .union 560 1552),
  (9, .union 572 784),
  (4, .union 572 1072),
  (13, .union 572 1552),
  (3, .union 770 800),
  (7, .union 784 1027),
  (1, .union 784 1568),
  (15, .union 800 1072),
  (3, .union 800 1568),
  (15, .union 1027 1312),
  (7, .union 1072 1312),
  (32, .union 1084 1984),
  (15, .union 1296 1568),
  (3, .union 1538 1552),
  (3, .union 1552 1792),
  (8, .score 1),
  (5, .score 4),
  (5, .score 5),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (332, .known 2047),
  (302, .known 2046)
]
def elevenOneProof114 : ShapeUnsat 11 elevenOneShape114 [] := .leaf elevenOneCombo114 (by decide +kernel)

def elevenOneShape115 : OmissionShape := [(1,1), (2,2), (3,2)]
private def elevenOneCombo115 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof115 : ShapeUnsat 11 elevenOneShape115 [] := .leaf elevenOneCombo115 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
