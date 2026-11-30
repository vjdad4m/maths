import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape18 : OmissionShape := [(1,0), (1,0), (2,1), (2,1), (2,1)]
private def elevenTwoCombo18 : ShapeLPCombo 11 := [
  (1, .score 0),
  (5, .score 1),
  (10, .score 4),
  (10, .score 7),
  (10, .score 10),
  (386, .known 2047),
  (339, .known 2046),
  (240, .known 2045)
]
def elevenTwoProof18 : ShapeUnsat 11 elevenTwoShape18 [] := .leaf elevenTwoCombo18 (by decide +kernel)

def elevenTwoShape19 : OmissionShape := [(1,0), (1,0), (2,1), (2,1), (3,0)]
private def elevenTwoCombo19 : ShapeLPCombo 11 := [
  (1, .score 0),
  (6, .score 1),
  (10, .score 4),
  (10, .score 7),
  (9, .score 8),
  (391, .known 2047),
  (344, .known 2046),
  (230, .known 2045)
]
def elevenTwoProof19 : ShapeUnsat 11 elevenTwoShape19 [] := .leaf elevenTwoCombo19 (by decide +kernel)

def elevenTwoShape21 : OmissionShape := [(1,0), (1,0), (2,1), (3,0), (3,0)]
private def elevenTwoCombo21 : ShapeLPCombo 11 := [
  (6, .score 0),
  (10, .score 4),
  (10, .score 5),
  (10, .score 8),
  (388, .known 2047),
  (223, .known 2046),
  (353, .known 2045)
]
def elevenTwoProof21 : ShapeUnsat 11 elevenTwoShape21 [] := .leaf elevenTwoCombo21 (by decide +kernel)

def elevenTwoShape22 : OmissionShape := [(1,0), (1,0), (2,1), (3,3)]
private def elevenTwoCombo22 : ShapeLPCombo 11 := [
  (5, .score 0),
  (5, .score 1),
  (11, .score 4),
  (6, .score 8),
  (6, .score 9),
  (6, .score 10),
  (412, .known 2047),
  (276, .known 2046),
  (276, .known 2045)
]
def elevenTwoProof22 : ShapeUnsat 11 elevenTwoShape22 [] := .leaf elevenTwoCombo22 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
