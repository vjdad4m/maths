import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape27 : OmissionShape := [(1,0), (1,0), (2,2), (3,2)]
private def elevenTwoCombo27 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (39, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof27 : ShapeUnsat 11 elevenTwoShape27 [] := .leaf elevenTwoCombo27 (by decide +kernel)

def elevenTwoShape28 : OmissionShape := [(1,0), (1,0), (2,2), (4,1)]
private def elevenTwoCombo28 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (1, .score 10),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof28 : ShapeUnsat 11 elevenTwoShape28 [] := .leaf elevenTwoCombo28 (by decide +kernel)

def elevenTwoShape29 : OmissionShape := [(1,0), (1,0), (2,2), (5,0)]
private def elevenTwoCombo29 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof29 : ShapeUnsat 11 elevenTwoShape29 [] := .leaf elevenTwoCombo29 (by decide +kernel)

def elevenTwoShape30 : OmissionShape := [(1,0), (1,0), (2,3), (3,1)]
private def elevenTwoCombo30 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (5, .score 4),
  (5, .score 5),
  (7, .score 6),
  (12, .score 10),
  (392, .known 2047),
  (286, .known 2046),
  (286, .known 2045)
]
def elevenTwoProof30 : ShapeUnsat 11 elevenTwoShape30 [] := .leaf elevenTwoCombo30 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
