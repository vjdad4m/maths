import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape40 : OmissionShape := [(1,0), (1,0), (3,1), (4,1)]
private def elevenTwoCombo40 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 10),
  (36, .known 2047),
  (33, .known 2046),
  (28, .known 2045)
]
def elevenTwoProof40 : ShapeUnsat 11 elevenTwoShape40 [] := .leaf elevenTwoCombo40 (by decide +kernel)

def elevenTwoShape41 : OmissionShape := [(1,0), (1,0), (3,1), (5,0)]
private def elevenTwoCombo41 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (36, .known 2047),
  (28, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof41 : ShapeUnsat 11 elevenTwoShape41 [] := .leaf elevenTwoCombo41 (by decide +kernel)

def elevenTwoShape42 : OmissionShape := [(1,0), (1,0), (3,2), (4,0)]
private def elevenTwoCombo42 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (38, .known 2047),
  (29, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof42 : ShapeUnsat 11 elevenTwoShape42 [] := .leaf elevenTwoCombo42 (by decide +kernel)

def elevenTwoShape44 : OmissionShape := [(1,0), (1,0), (4,0), (4,1)]
private def elevenTwoCombo44 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof44 : ShapeUnsat 11 elevenTwoShape44 [] := .leaf elevenTwoCombo44 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
