import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape132 : OmissionShape := [(1,1), (1,1), (2,0), (3,2)]
private def elevenTwoCombo132 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (7, .score 4),
  (7, .score 9),
  (3, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof132 : ShapeUnsat 11 elevenTwoShape132 [] := .leaf elevenTwoCombo132 (by decide +kernel)

def elevenTwoShape133 : OmissionShape := [(1,1), (1,1), (2,0), (4,1)]
private def elevenTwoCombo133 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof133 : ShapeUnsat 11 elevenTwoShape133 [] := .leaf elevenTwoCombo133 (by decide +kernel)

def elevenTwoShape134 : OmissionShape := [(1,1), (1,1), (2,0), (5,0)]
private def elevenTwoCombo134 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof134 : ShapeUnsat 11 elevenTwoShape134 [] := .leaf elevenTwoCombo134 (by decide +kernel)

def elevenTwoShape135 : OmissionShape := [(1,1), (1,1), (2,1), (2,2)]
private def elevenTwoCombo135 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (7, .score 6),
  (6, .score 9),
  (4, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof135 : ShapeUnsat 11 elevenTwoShape135 [] := .leaf elevenTwoCombo135 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
