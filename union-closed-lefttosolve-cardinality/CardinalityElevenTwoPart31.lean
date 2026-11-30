import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape145 : OmissionShape := [(1,1), (1,1), (6,1)]
private def elevenTwoCombo145 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof145 : ShapeUnsat 11 elevenTwoShape145 [] := .leaf elevenTwoCombo145 (by decide +kernel)

def elevenTwoShape146 : OmissionShape := [(1,1), (1,1), (7,0)]
private def elevenTwoCombo146 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof146 : ShapeUnsat 11 elevenTwoShape146 [] := .leaf elevenTwoCombo146 (by decide +kernel)

def elevenTwoShape147 : OmissionShape := [(1,1), (1,2), (2,0), (2,0), (2,0)]
private def elevenTwoCombo147 : ShapeLPCombo 11 := [
  (25, .union 11 1920),
  (2, .union 19 28),
  (1, .union 19 1539),
  (14, .union 19 1544),
  (8, .union 19 1560),
  (9, .union 28 99),
  (16, .union 28 480),
  (9, .union 28 1632),
  (26, .union 98 400),
  (21, .union 99 392),
  (7, .union 104 1538),
  (19, .union 104 1552),
  (13, .union 104 1920),
  (28, .union 112 1539),
  (10, .union 112 1920),
  (17, .union 120 392),
  (26, .union 386 1632),
  (1, .union 387 400),
  (24, .union 387 1544),
  (6, .union 387 1632),
  (2, .union 400 1539),
  (9, .union 400 1560),
  (2, .union 408 480),
  (1, .union 408 1544),
  (8, .union 408 1552),
  (7, .union 408 1632),
  (19, .union 480 1538),
  (11, .union 480 1552),
  (5, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (3, .score 7),
  (3, .score 9),
  (226, .known 2047),
  (206, .known 2046),
  (206, .known 2043)
]
def elevenTwoProof147 : ShapeUnsat 11 elevenTwoShape147 [] := .leaf elevenTwoCombo147 (by decide +kernel)

def elevenTwoShape148 : OmissionShape := [(1,1), (1,2), (2,0), (2,2)]
private def elevenTwoCombo148 : ShapeLPCombo 11 := [
  (16, .union 11 112),
  (9, .union 11 1920),
  (9, .union 19 104),
  (16, .union 19 1920),
  (9, .union 28 98),
  (9, .union 28 1120),
  (21, .union 28 1632),
  (17, .union 98 120),
  (1, .union 99 616),
  (10, .union 99 624),
  (19, .union 99 1128),
  (20, .union 104 1027),
  (12, .union 104 1136),
  (2, .union 106 120),
  (12, .union 112 536),
  (13, .union 112 1920),
  (2, .union 114 608),
  (2, .union 120 610),
  (6, .union 124 1120),
  (17, .union 124 1544),
  (8, .union 515 1120),
  (16, .union 515 1552),
  (2, .union 530 536),
  (3, .union 536 1136),
  (16, .union 540 616),
  (3, .union 540 1920),
  (2, .union 608 1034),
  (17, .union 608 1048),
  (15, .union 608 1052),
  (2, .union 608 1122),
  (2, .union 608 1128),
  (1, .union 608 1552),
  (4, .union 616 1120),
  (11, .union 624 1120),
  (4, .union 1027 1052),
  (2, .union 1120 1538),
  (6, .union 1136 1920),
  (5, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (3, .score 9),
  (3, .score 10),
  (229, .known 2047),
  (208, .known 2046),
  (208, .known 2043)
]
def elevenTwoProof148 : ShapeUnsat 11 elevenTwoShape148 [] := .leaf elevenTwoCombo148 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
