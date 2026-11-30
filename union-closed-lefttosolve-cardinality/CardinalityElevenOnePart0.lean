import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape0 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (2,0), (2,0)]
private def elevenOneCombo0 : ShapeLPCombo 11 := [
  (287, .union 7 120),
  (43, .union 7 480),
  (90, .union 7 1561),
  (107, .union 7 1920),
  (241, .union 25 391),
  (67, .union 25 480),
  (221, .union 25 1632),
  (107, .union 30 481),
  (354, .union 30 1920),
  (27, .union 31 120),
  (214, .union 31 1537),
  (13, .union 97 390),
  (207, .union 97 408),
  (180, .union 97 1542),
  (127, .union 97 1560),
  (231, .union 102 385),
  (231, .union 102 408),
  (107, .union 103 121),
  (134, .union 103 390),
  (147, .union 120 385),
  (134, .union 121 1921),
  (150, .union 385 1561),
  (314, .union 390 1537),
  (23, .union 408 1542),
  (241, .union 409 1560),
  (257, .union 480 1542),
  (94, .union 480 1560),
  (134, .union 481 1633),
  (241, .union 1543 1632),
  (107, .union 1633 1921),
  (27, .score 0),
  (47, .score 1),
  (47, .score 3),
  (47, .score 5),
  (47, .score 7),
  (47, .score 9),
  (2867, .known 2047),
  (2045, .known 2046)
]
def elevenOneProof0 : ShapeUnsat 11 elevenOneShape0 [] := .leaf elevenOneCombo0 (by decide +kernel)

def elevenOneShape1 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (2,2)]
private def elevenOneCombo1 : ShapeLPCombo 11 := [
  (9, .union 7 120),
  (7, .union 7 609),
  (13, .union 7 1048),
  (29, .union 7 1920),
  (23, .union 25 102),
  (5, .union 25 103),
  (26, .union 25 518),
  (5, .union 25 1121),
  (1, .union 30 1030),
  (33, .union 30 1120),
  (15, .union 30 1920),
  (7, .union 31 519),
  (18, .union 31 609),
  (5, .union 31 1120),
  (33, .union 97 536),
  (26, .union 97 1048),
  (24, .union 102 537),
  (1, .union 102 1120),
  (26, .union 103 608),
  (18, .union 120 1030),
  (21, .union 120 1031),
  (9, .union 121 518),
  (21, .union 121 1537),
  (4, .union 518 1031),
  (19, .union 519 1121),
  (6, .union 536 1030),
  (1, .union 537 1121),
  (14, .union 608 1921),
  (13, .union 1030 1049),
  (12, .union 1049 1921),
  (2, .score 0),
  (5, .score 1),
  (5, .score 3),
  (5, .score 5),
  (5, .score 9),
  (5, .score 10),
  (302, .known 2047),
  (225, .known 2046)
]
def elevenOneProof1 : ShapeUnsat 11 elevenOneShape1 [] := .leaf elevenOneCombo1 (by decide +kernel)

def elevenOneShape2 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (3,1)]
private def elevenOneCombo2 : ShapeLPCombo 11 := [
  (1, .score 0),
  (10, .score 1),
  (10, .score 3),
  (10, .score 5),
  (15, .score 10),
  (508, .known 2047),
  (445, .known 2046)
]
def elevenOneProof2 : ShapeUnsat 11 elevenOneShape2 [] := .leaf elevenOneCombo2 (by decide +kernel)

def elevenOneShape3 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (4,0)]
private def elevenOneCombo3 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 5),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof3 : ShapeUnsat 11 elevenOneShape3 [] := .leaf elevenOneCombo3 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
