import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape49 : OmissionShape := [(1,0), (2,2), (5,1)]
private def elevenOneCombo49 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 10),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof49 : ShapeUnsat 11 elevenOneShape49 [] := .leaf elevenOneCombo49 (by decide +kernel)

def elevenOneShape50 : OmissionShape := [(1,0), (2,2), (6,0)]
private def elevenOneCombo50 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 5),
  (54, .known 2047),
  (41, .known 2046)
]
def elevenOneProof50 : ShapeUnsat 11 elevenOneShape50 [] := .leaf elevenOneCombo50 (by decide +kernel)

def elevenOneShape51 : OmissionShape := [(1,0), (2,3), (2,3)]
private def elevenOneCombo51 : ShapeLPCombo 11 := [
  (1355, .union 25 800),
  (1645, .union 25 1537),
  (581, .union 41 304),
  (97, .union 41 1281),
  (2322, .union 41 1544),
  (677, .union 49 552),
  (2322, .union 49 1288),
  (2322, .union 56 1552),
  (1064, .union 62 776),
  (1838, .union 62 1048),
  (677, .union 265 529),
  (2322, .union 265 1296),
  (1355, .union 273 1537),
  (1645, .union 273 1984),
  (97, .union 280 304),
  (968, .union 280 800),
  (1258, .union 280 1064),
  (677, .union 289 521),
  (774, .union 289 1033),
  (1548, .union 289 1072),
  (2322, .union 296 1057),
  (1645, .union 304 552),
  (2322, .union 521 1041),
  (2322, .union 529 1792),
  (1500, .union 536 769),
  (822, .union 536 1568),
  (2225, .union 545 1033),
  (677, .union 545 1041),
  (97, .union 545 1072),
  (2322, .union 560 1281),
  (1500, .union 769 1568),
  (677, .union 776 1072),
  (581, .union 776 1312),
  (1064, .union 784 1064),
  (1258, .union 784 1312),
  (484, .union 1048 1312),
  (677, .union 1057 1984),
  (581, .union 1281 1984),
  (290, .score 0),
  (387, .score 3),
  (387, .score 4),
  (387, .score 5),
  (387, .score 8),
  (387, .score 9),
  (387, .score 10),
  (28737, .known 2047),
  (20029, .known 2046)
]
def elevenOneProof51 : ShapeUnsat 11 elevenOneShape51 [] := .leaf elevenOneCombo51 (by decide +kernel)

def elevenOneShape52 : OmissionShape := [(1,0), (2,3), (3,2)]
private def elevenOneCombo52 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (52, .known 2047),
  (44, .known 2046)
]
def elevenOneProof52 : ShapeUnsat 11 elevenOneShape52 [] := .leaf elevenOneCombo52 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
