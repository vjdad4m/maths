import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape17 : OmissionShape := [(1,0), (2,0), (2,2), (3,1)]
private def elevenOneCombo17 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 5),
  (1, .score 6),
  (2, .score 10),
  (51, .known 2047),
  (44, .known 2046)
]
def elevenOneProof17 : ShapeUnsat 11 elevenOneShape17 [] := .leaf elevenOneCombo17 (by decide +kernel)

def elevenOneShape18 : OmissionShape := [(1,0), (2,0), (2,2), (4,0)]
private def elevenOneCombo18 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof18 : ShapeUnsat 11 elevenOneShape18 [] := .leaf elevenOneCombo18 (by decide +kernel)

def elevenOneShape19 : OmissionShape := [(1,0), (2,0), (2,3), (3,0)]
private def elevenOneCombo19 : ShapeLPCombo 11 := [
  (8, .union 7 161),
  (5, .union 7 225),
  (2, .union 7 1824),
  (26, .union 7 1856),
  (33, .union 7 1920),
  (40, .union 38 193),
  (8, .union 39 70),
  (4, .union 39 193),
  (32, .union 39 1793),
  (8, .union 70 135),
  (8, .union 70 161),
  (10, .union 70 224),
  (7, .union 70 1856),
  (26, .union 71 1793),
  (17, .union 71 1824),
  (7, .union 97 134),
  (17, .union 97 135),
  (19, .union 97 1792),
  (18, .union 134 1792),
  (14, .union 134 1824),
  (19, .union 135 1793),
  (28, .union 161 1792),
  (6, .score 1),
  (5, .score 5),
  (5, .score 6),
  (5, .score 7),
  (8, .score 8),
  (327, .known 2047),
  (289, .known 2046)
]
def elevenOneProof19 : ShapeUnsat 11 elevenOneShape19 [] := .leaf elevenOneCombo19 (by decide +kernel)

def elevenOneShape21 : OmissionShape := [(1,0), (2,0), (3,0), (3,2)]
private def elevenOneCombo21 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof21 : ShapeUnsat 11 elevenOneShape21 [] := .leaf elevenOneCombo21 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
