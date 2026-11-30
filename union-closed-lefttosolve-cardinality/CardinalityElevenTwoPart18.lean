import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape79 : OmissionShape := [(1,0), (1,1), (4,0), (4,0)]
private def elevenTwoCombo79 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof79 : ShapeUnsat 11 elevenTwoShape79 [] := .leaf elevenTwoCombo79 (by decide +kernel)

def elevenTwoShape80 : OmissionShape := [(1,0), (1,1), (4,4)]
private def elevenTwoCombo80 : ShapeLPCombo 11 := [
  (5, .score 0),
  (10, .score 2),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (5, .score 10),
  (379, .known 2047),
  (241, .known 2046),
  (345, .known 2045)
]
def elevenTwoProof80 : ShapeUnsat 11 elevenTwoShape80 [] := .leaf elevenTwoCombo80 (by decide +kernel)

def elevenTwoShape81 : OmissionShape := [(1,0), (1,1), (5,3)]
private def elevenTwoCombo81 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (35, .known 2047),
  (29, .known 2046),
  (32, .known 2045)
]
def elevenTwoProof81 : ShapeUnsat 11 elevenTwoShape81 [] := .leaf elevenTwoCombo81 (by decide +kernel)

def elevenTwoShape82 : OmissionShape := [(1,0), (1,1), (6,2)]
private def elevenTwoCombo82 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 9),
  (35, .known 2047),
  (29, .known 2046),
  (32, .known 2045)
]
def elevenTwoProof82 : ShapeUnsat 11 elevenTwoShape82 [] := .leaf elevenTwoCombo82 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
