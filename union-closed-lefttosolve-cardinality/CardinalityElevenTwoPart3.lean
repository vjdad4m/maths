import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape14 : OmissionShape := [(1,0), (1,0), (2,0), (4,3)]
private def elevenTwoCombo14 : ShapeLPCombo 11 := [
  (3, .score 0),
  (4, .score 1),
  (10, .score 2),
  (6, .score 8),
  (6, .score 9),
  (6, .score 10),
  (396, .known 2047),
  (293, .known 2046),
  (276, .known 2045)
]
def elevenTwoProof14 : ShapeUnsat 11 elevenTwoShape14 [] := .leaf elevenTwoCombo14 (by decide +kernel)

def elevenTwoShape15 : OmissionShape := [(1,0), (1,0), (2,0), (5,2)]
private def elevenTwoCombo15 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 9),
  (1, .score 10),
  (39, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof15 : ShapeUnsat 11 elevenTwoShape15 [] := .leaf elevenTwoCombo15 (by decide +kernel)

def elevenTwoShape16 : OmissionShape := [(1,0), (1,0), (2,0), (6,1)]
private def elevenTwoCombo16 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof16 : ShapeUnsat 11 elevenTwoShape16 [] := .leaf elevenTwoCombo16 (by decide +kernel)

def elevenTwoShape17 : OmissionShape := [(1,0), (1,0), (2,0), (7,0)]
private def elevenTwoCombo17 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 4),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof17 : ShapeUnsat 11 elevenTwoShape17 [] := .leaf elevenTwoCombo17 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
