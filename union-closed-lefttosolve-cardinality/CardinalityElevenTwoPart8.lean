import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape36 : OmissionShape := [(1,0), (1,0), (3,0), (4,2)]
private def elevenTwoCombo36 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 9),
  (1, .score 10),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof36 : ShapeUnsat 11 elevenTwoShape36 [] := .leaf elevenTwoCombo36 (by decide +kernel)

def elevenTwoShape37 : OmissionShape := [(1,0), (1,0), (3,0), (5,1)]
private def elevenTwoCombo37 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof37 : ShapeUnsat 11 elevenTwoShape37 [] := .leaf elevenTwoCombo37 (by decide +kernel)

def elevenTwoShape38 : OmissionShape := [(1,0), (1,0), (3,0), (6,0)]
private def elevenTwoCombo38 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 5),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof38 : ShapeUnsat 11 elevenTwoShape38 [] := .leaf elevenTwoCombo38 (by decide +kernel)

def elevenTwoShape39 : OmissionShape := [(1,0), (1,0), (3,1), (3,2)]
private def elevenTwoCombo39 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof39 : ShapeUnsat 11 elevenTwoShape39 [] := .leaf elevenTwoCombo39 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
