import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape66 : OmissionShape := [(1,0), (1,1), (2,1), (4,1)]
private def elevenTwoCombo66 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof66 : ShapeUnsat 11 elevenTwoShape66 [] := .leaf elevenTwoCombo66 (by decide +kernel)

def elevenTwoShape67 : OmissionShape := [(1,0), (1,1), (2,1), (5,0)]
private def elevenTwoCombo67 : ShapeLPCombo 11 := [
  (1, .score 5),
  (1, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof67 : ShapeUnsat 11 elevenTwoShape67 [] := .leaf elevenTwoCombo67 (by decide +kernel)

def elevenTwoShape68 : OmissionShape := [(1,0), (1,1), (2,2), (2,2)]
private def elevenTwoCombo68 : ShapeLPCombo 11 := [
  (2, .score 0),
  (7, .score 2),
  (6, .score 5),
  (6, .score 6),
  (6, .score 9),
  (6, .score 10),
  (359, .known 2047),
  (282, .known 2046),
  (326, .known 2045)
]
def elevenTwoProof68 : ShapeUnsat 11 elevenTwoShape68 [] := .leaf elevenTwoCombo68 (by decide +kernel)

def elevenTwoShape69 : OmissionShape := [(1,0), (1,1), (2,2), (3,1)]
private def elevenTwoCombo69 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 5),
  (1, .score 6),
  (1, .score 10),
  (37, .known 2047),
  (25, .known 2046),
  (34, .known 2045)
]
def elevenTwoProof69 : ShapeUnsat 11 elevenTwoShape69 [] := .leaf elevenTwoCombo69 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
