import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape53 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (2,2)]
private def elevenTwoCombo53 : ShapeLPCombo 11 := [
  (19, .union 7 536),
  (24, .union 7 1920),
  (18, .union 25 101),
  (16, .union 25 608),
  (14, .union 25 1920),
  (4, .union 28 102),
  (4, .union 28 1048),
  (8, .union 28 1120),
  (8, .union 28 1537),
  (2, .union 29 536),
  (1, .union 29 1048),
  (15, .union 29 1537),
  (8, .union 30 536),
  (22, .union 30 1121),
  (11, .union 97 518),
  (19, .union 97 1031),
  (18, .union 97 1048),
  (9, .union 102 120),
  (4, .union 102 609),
  (12, .union 102 1921),
  (8, .union 120 518),
  (19, .union 120 519),
  (8, .union 518 608),
  (2, .union 536 609),
  (15, .union 537 1120),
  (4, .union 537 1121),
  (7, .union 537 1921),
  (7, .union 608 1921),
  (15, .union 609 1049),
  (5, .union 609 1921),
  (8, .union 1030 1048),
  (11, .union 1030 1049),
  (8, .union 1030 1120),
  (1, .score 0),
  (5, .score 2),
  (4, .score 3),
  (4, .score 5),
  (4, .score 9),
  (4, .score 10),
  (232, .known 2047),
  (184, .known 2046),
  (211, .known 2045)
]
def elevenTwoProof53 : ShapeUnsat 11 elevenTwoShape53 [] := .leaf elevenTwoCombo53 (by decide +kernel)

def elevenTwoShape54 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (3,1)]
private def elevenTwoCombo54 : ShapeLPCombo 11 := [
  (1, .score 0),
  (8, .score 2),
  (7, .score 3),
  (7, .score 5),
  (9, .score 10),
  (350, .known 2047),
  (301, .known 2046),
  (318, .known 2045)
]
def elevenTwoProof54 : ShapeUnsat 11 elevenTwoShape54 [] := .leaf elevenTwoCombo54 (by decide +kernel)

def elevenTwoShape55 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (4,0)]
private def elevenTwoCombo55 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 5),
  (1, .score 7),
  (36, .known 2047),
  (28, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof55 : ShapeUnsat 11 elevenTwoShape55 [] := .leaf elevenTwoCombo55 (by decide +kernel)

def elevenTwoShape56 : OmissionShape := [(1,0), (1,1), (2,0), (2,1), (2,1)]
private def elevenTwoCombo56 : ShapeLPCombo 11 := [
  (9, .score 2),
  (6, .score 3),
  (9, .score 7),
  (9, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2045)
]
def elevenTwoProof56 : ShapeUnsat 11 elevenTwoShape56 [] := .leaf elevenTwoCombo56 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
