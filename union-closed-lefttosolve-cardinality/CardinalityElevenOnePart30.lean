import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape138 : OmissionShape := [(1,1), (8,1)]
private def elevenOneCombo138 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 2),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof138 : ShapeUnsat 11 elevenOneShape138 [] := .leaf elevenOneCombo138 (by decide +kernel)

def elevenOneShape140 : OmissionShape := [(1,2), (2,0), (2,0), (2,0), (2,0)]
private def elevenOneCombo140 : ShapeLPCombo 11 := [
  (120, .union 7 120),
  (28, .union 7 1538),
  (148, .union 7 1920),
  (71, .union 26 480),
  (91, .union 26 1632),
  (237, .union 26 1920),
  (149, .union 28 480),
  (125, .union 28 1632),
  (50, .union 28 1920),
  (47, .union 28 1924),
  (163, .union 98 388),
  (236, .union 98 408),
  (372, .union 100 1560),
  (108, .union 120 388),
  (212, .union 120 1538),
  (134, .union 120 1634),
  (240, .union 386 1632),
  (177, .union 386 1656),
  (118, .union 388 1632),
  (271, .union 408 1540),
  (91, .union 408 1564),
  (162, .union 410 1920),
  (119, .union 412 504),
  (89, .union 480 1538),
  (101, .union 480 1540),
  (188, .union 480 1560),
  (92, .union 482 504),
  (70, .union 482 1538),
  (15, .union 484 1560),
  (103, .union 484 2016),
  (99, .union 504 1656),
  (134, .union 1562 2016),
  (72, .union 1924 2016),
  (49, .score 1),
  (53, .score 2),
  (38, .score 3),
  (38, .score 5),
  (36, .score 7),
  (38, .score 9),
  (2782, .known 2047),
  (2529, .known 2046)
]
def elevenOneProof140 : ShapeUnsat 11 elevenOneShape140 [] := .leaf elevenOneCombo140 (by decide +kernel)

def elevenOneShape141 : OmissionShape := [(1,2), (2,0), (2,0), (2,2)]
private def elevenOneCombo141 : ShapeLPCombo 11 := [
  (30, .union 7 120),
  (7, .union 7 610),
  (10, .union 7 1048),
  (25, .union 26 100),
  (9, .union 26 519),
  (11, .union 26 1144),
  (4, .union 26 1560),
  (14, .union 28 1050),
  (5, .union 28 1538),
  (30, .union 28 1920),
  (1, .union 30 1048),
  (21, .union 30 1120),
  (11, .union 31 538),
  (13, .union 31 1120),
  (18, .union 98 536),
  (15, .union 98 1052),
  (15, .union 98 1124),
  (11, .union 100 540),
  (4, .union 100 1632),
  (9, .union 100 1920),
  (10, .union 102 518),
  (12, .union 102 632),
  (18, .union 103 536),
  (1, .union 103 1050),
  (5, .union 103 1540),
  (11, .union 120 612),
  (14, .union 120 1030),
  (6, .union 120 1122),
  (20, .union 122 608),
  (3, .union 122 610),
  (3, .union 122 1048),
  (10, .union 124 1031),
  (9, .union 124 1120),
  (7, .union 124 1144),
  (4, .union 536 1031),
  (20, .union 608 1048),
  (10, .union 1048 1122),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (4, .score 5),
  (5, .score 9),
  (5, .score 10),
  (287, .known 2047),
  (261, .known 2046)
]
def elevenOneProof141 : ShapeUnsat 11 elevenOneShape141 [] := .leaf elevenOneCombo141 (by decide +kernel)

def elevenOneShape142 : OmissionShape := [(1,2), (2,0), (2,0), (3,1)]
private def elevenOneCombo142 : ShapeLPCombo 11 := [
  (8, .score 1),
  (8, .score 2),
  (8, .score 3),
  (8, .score 5),
  (12, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof142 : ShapeUnsat 11 elevenOneShape142 [] := .leaf elevenOneCombo142 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
