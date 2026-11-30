import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape141 : OmissionShape := [(1,1), (1,1), (3,0), (4,0)]
private def elevenTwoCombo141 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof141 : ShapeUnsat 11 elevenTwoShape141 [] := .leaf elevenTwoCombo141 (by decide +kernel)

def elevenTwoShape142 : OmissionShape := [(1,1), (1,1), (3,4)]
private def elevenTwoCombo142 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (6, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof142 : ShapeUnsat 11 elevenTwoShape142 [] := .leaf elevenTwoCombo142 (by decide +kernel)

def elevenTwoShape143 : OmissionShape := [(1,1), (1,1), (4,3)]
private def elevenTwoCombo143 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof143 : ShapeUnsat 11 elevenTwoShape143 [] := .leaf elevenTwoCombo143 (by decide +kernel)

def elevenTwoShape144 : OmissionShape := [(1,1), (1,1), (5,2)]
private def elevenTwoCombo144 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof144 : ShapeUnsat 11 elevenTwoShape144 [] := .leaf elevenTwoCombo144 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
