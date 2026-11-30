import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape149 : OmissionShape := [(1,1), (1,2), (2,0), (3,1)]
private def elevenTwoCombo149 : ShapeLPCombo 11 := [
  (8, .score 1),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (9, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof149 : ShapeUnsat 11 elevenTwoShape149 [] := .leaf elevenTwoCombo149 (by decide +kernel)

def elevenTwoShape150 : OmissionShape := [(1,1), (1,2), (2,0), (4,0)]
private def elevenTwoCombo150 : ShapeLPCombo 11 := [
  (8, .score 1),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (9, .score 7),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof150 : ShapeUnsat 11 elevenTwoShape150 [] := .leaf elevenTwoCombo150 (by decide +kernel)

def elevenTwoShape151 : OmissionShape := [(1,1), (1,2), (2,1), (2,1)]
private def elevenTwoCombo151 : ShapeLPCombo 11 := [
  (7, .score 1),
  (6, .score 3),
  (4, .score 4),
  (7, .score 7),
  (7, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof151 : ShapeUnsat 11 elevenTwoShape151 [] := .leaf elevenTwoCombo151 (by decide +kernel)

def elevenTwoShape152 : OmissionShape := [(1,1), (1,2), (2,1), (3,0)]
private def elevenTwoCombo152 : ShapeLPCombo 11 := [
  (7, .score 1),
  (3, .score 3),
  (7, .score 4),
  (7, .score 7),
  (7, .score 8),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof152 : ShapeUnsat 11 elevenTwoShape152 [] := .leaf elevenTwoCombo152 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
