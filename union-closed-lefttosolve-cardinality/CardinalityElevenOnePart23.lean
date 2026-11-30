import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape108 : OmissionShape := [(1,1), (2,1), (2,4)]
private def elevenOneCombo108 : ShapeLPCombo 11 := [
  (54, .union 19 387),
  (87, .union 19 643),
  (6, .union 28 131),
  (225, .union 28 515),
  (276, .union 28 1027),
  (66, .union 30 259),
  (79, .union 30 387),
  (7, .union 31 642),
  (140, .union 31 1283),
  (319, .union 131 1052),
  (93, .union 131 1282),
  (24, .union 131 1296),
  (218, .union 156 1155),
  (101, .union 156 1408),
  (47, .union 259 784),
  (7, .union 259 896),
  (6, .union 259 1539),
  (208, .union 259 1664),
  (109, .union 259 2016),
  (153, .union 284 386),
  (167, .union 284 1792),
  (60, .union 386 642),
  (95, .union 387 771),
  (9, .union 387 1408),
  (47, .union 400 643),
  (51, .union 515 540),
  (47, .union 515 656),
  (96, .union 515 1283),
  (23, .union 515 1296),
  (26, .union 540 771),
  (17, .union 540 1027),
  (81, .union 540 1664),
  (144, .union 540 1792),
  (47, .union 642 1552),
  (60, .union 642 1664),
  (38, .union 642 1792),
  (102, .union 643 1027),
  (153, .union 770 1154),
  (60, .union 770 1282),
  (115, .union 771 1920),
  (60, .union 896 1154),
  (18, .union 896 1155),
  (212, .union 896 1538),
  (51, .union 896 1539),
  (47, .union 1027 1168),
  (60, .union 1282 1408),
  (179, .union 1408 1539),
  (52, .score 1),
  (76, .score 4),
  (33, .score 7),
  (33, .score 8),
  (33, .score 9),
  (33, .score 10),
  (2855, .known 2047),
  (2596, .known 2046)
]
def elevenOneProof108 : ShapeUnsat 11 elevenOneShape108 [] := .leaf elevenOneCombo108 (by decide +kernel)

def elevenOneShape109 : OmissionShape := [(1,1), (2,1), (3,0), (3,0)]
private def elevenOneCombo109 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 8),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof109 : ShapeUnsat 11 elevenOneShape109 [] := .leaf elevenOneCombo109 (by decide +kernel)

def elevenOneShape110 : OmissionShape := [(1,1), (2,1), (3,3)]
private def elevenOneCombo110 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof110 : ShapeUnsat 11 elevenOneShape110 [] := .leaf elevenOneCombo110 (by decide +kernel)

def elevenOneShape111 : OmissionShape := [(1,1), (2,1), (4,2)]
private def elevenOneCombo111 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 4),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof111 : ShapeUnsat 11 elevenOneShape111 [] := .leaf elevenOneCombo111 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
