import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape70 : OmissionShape := [(1,0), (1,1), (2,2), (4,0)]
private def elevenTwoCombo70 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (37, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof70 : ShapeUnsat 11 elevenTwoShape70 [] := .leaf elevenTwoCombo70 (by decide +kernel)

def elevenTwoShape71 : OmissionShape := [(1,0), (1,1), (2,3), (3,0)]
private def elevenTwoCombo71 : ShapeLPCombo 11 := [
  (15, .union 7 193),
  (18, .union 7 1824),
  (8, .union 7 1920),
  (18, .union 37 1793),
  (2, .union 38 1796),
  (24, .union 38 1921),
  (20, .union 39 1792),
  (6, .union 69 1792),
  (12, .union 69 1796),
  (15, .union 70 97),
  (2, .union 70 164),
  (8, .union 70 248),
  (12, .union 71 1793),
  (7, .union 71 1857),
  (9, .union 97 135),
  (1, .union 97 1792),
  (7, .union 97 1793),
  (2, .union 100 135),
  (2, .union 133 193),
  (15, .union 133 1856),
  (15, .union 134 1792),
  (10, .union 134 1920),
  (8, .union 135 1792),
  (1, .union 161 1792),
  (14, .union 161 1824),
  (17, .union 161 1857),
  (14, .union 193 1793),
  (17, .union 224 1856),
  (8, .union 225 1825),
  (12, .union 248 1920),
  (14, .union 1798 1825),
  (2, .union 1825 1920),
  (1, .score 0),
  (5, .score 2),
  (3, .score 5),
  (3, .score 6),
  (3, .score 7),
  (5, .score 8),
  (237, .known 2047),
  (191, .known 2046),
  (215, .known 2045)
]
def elevenTwoProof71 : ShapeUnsat 11 elevenTwoShape71 [] := .leaf elevenTwoCombo71 (by decide +kernel)

def elevenTwoShape73 : OmissionShape := [(1,0), (1,1), (3,0), (3,2)]
private def elevenTwoCombo73 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (37, .known 2047),
  (26, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof73 : ShapeUnsat 11 elevenTwoShape73 [] := .leaf elevenTwoCombo73 (by decide +kernel)

def elevenTwoShape74 : OmissionShape := [(1,0), (1,1), (3,0), (4,1)]
private def elevenTwoCombo74 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof74 : ShapeUnsat 11 elevenTwoShape74 [] := .leaf elevenTwoCombo74 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
