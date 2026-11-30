import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape114 : OmissionShape := [(1,0), (1,3), (6,0)]
private def elevenTwoCombo114 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (38, .known 2047),
  (23, .known 2046),
  (35, .known 2045)
]
def elevenTwoProof114 : ShapeUnsat 11 elevenTwoShape114 [] := .leaf elevenTwoCombo114 (by decide +kernel)

def elevenTwoShape118 : OmissionShape := [(1,0), (1,4), (3,2)]
private def elevenTwoCombo118 : ShapeLPCombo 11 := [
  (146, .union 13 529),
  (99, .union 13 1041),
  (104, .union 13 1057),
  (64, .union 21 41),
  (39, .union 21 1033),
  (196, .union 21 1060),
  (51, .union 21 1544),
  (16, .union 25 37),
  (148, .union 25 532),
  (170, .union 25 1044),
  (16, .union 25 1985),
  (11, .union 28 524),
  (39, .union 28 545),
  (100, .union 28 1057),
  (190, .union 28 1072),
  (32, .union 37 529),
  (196, .union 37 552),
  (106, .union 37 1041),
  (90, .union 41 548),
  (196, .union 41 560),
  (22, .union 44 521),
  (11, .union 44 548),
  (16, .union 44 1029),
  (292, .union 44 1984),
  (95, .union 49 548),
  (196, .union 49 1036),
  (51, .union 49 1568),
  (8, .union 49 1984),
  (205, .union 56 517),
  (24, .union 56 524),
  (112, .union 56 545),
  (183, .union 521 1029),
  (160, .union 524 1033),
  (26, .union 529 1044),
  (48, .union 532 545),
  (5, .union 545 1033),
  (6, .union 1029 1072),
  (24, .score 0),
  (26, .score 2),
  (26, .score 3),
  (26, .score 4),
  (26, .score 5),
  (46, .score 9),
  (46, .score 10),
  (2422, .known 2047),
  (1688, .known 2046),
  (2202, .known 2045)
]
def elevenTwoProof118 : ShapeUnsat 11 elevenTwoShape118 [] := .leaf elevenTwoCombo118 (by decide +kernel)

def elevenTwoShape119 : OmissionShape := [(1,0), (1,4), (4,1)]
private def elevenTwoCombo119 : ShapeLPCombo 11 := [
  (4, .score 0),
  (5, .score 2),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (10, .score 10),
  (375, .known 2047),
  (250, .known 2046),
  (341, .known 2045)
]
def elevenTwoProof119 : ShapeUnsat 11 elevenTwoShape119 [] := .leaf elevenTwoCombo119 (by decide +kernel)

def elevenTwoShape120 : OmissionShape := [(1,0), (1,4), (5,0)]
private def elevenTwoCombo120 : ShapeLPCombo 11 := [
  (3, .score 0),
  (5, .score 2),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (10, .score 6),
  (365, .known 2047),
  (270, .known 2046),
  (332, .known 2045)
]
def elevenTwoProof120 : ShapeUnsat 11 elevenTwoShape120 [] := .leaf elevenTwoCombo120 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
