import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape5 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (5,0)]
private def elevenTwoCombo5 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 4),
  (1, .score 6),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof5 : ShapeUnsat 11 elevenTwoShape5 [] := .leaf elevenTwoCombo5 (by decide +kernel)

def elevenTwoShape6 : OmissionShape := [(1,0), (1,0), (2,0), (2,1), (2,2)]
private def elevenTwoCombo6 : ShapeLPCombo 11 := [
  (20, .union 13 67),
  (18, .union 13 624),
  (12, .union 13 1538),
  (17, .union 14 113),
  (3, .union 14 114),
  (16, .union 14 1136),
  (14, .union 14 1537),
  (15, .union 15 114),
  (29, .union 15 1920),
  (6, .union 76 525),
  (12, .union 76 1027),
  (4, .union 77 525),
  (8, .union 112 515),
  (20, .union 112 524),
  (20, .union 112 1037),
  (24, .union 113 1027),
  (10, .union 114 1036),
  (2, .union 114 1136),
  (5, .union 114 1538),
  (4, .union 114 1539),
  (5, .union 115 525),
  (21, .union 115 526),
  (17, .union 515 1036),
  (3, .union 515 1037),
  (8, .union 515 1038),
  (13, .union 524 1038),
  (8, .union 525 1920),
  (6, .union 1036 1537),
  (2, .score 0),
  (2, .score 1),
  (4, .score 2),
  (6, .score 6),
  (4, .score 9),
  (4, .score 10),
  (254, .known 2047),
  (194, .known 2046),
  (189, .known 2045)
]
def elevenTwoProof6 : ShapeUnsat 11 elevenTwoShape6 [] := .leaf elevenTwoCombo6 (by decide +kernel)

def elevenTwoShape7 : OmissionShape := [(1,0), (1,0), (2,0), (2,1), (3,1)]
private def elevenTwoCombo7 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 10),
  (35, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof7 : ShapeUnsat 11 elevenTwoShape7 [] := .leaf elevenTwoCombo7 (by decide +kernel)

def elevenTwoShape8 : OmissionShape := [(1,0), (1,0), (2,0), (2,1), (4,0)]
private def elevenTwoCombo8 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 7),
  (35, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof8 : ShapeUnsat 11 elevenTwoShape8 [] := .leaf elevenTwoCombo8 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
