import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenFourShape11 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (3,0), (3,1)]
private def elevenFourCombo11 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 10),
  (22, .known 2047),
  (19, .known 2046),
  (19, .known 2045),
  (19, .known 2043),
  (19, .known 2039)
]
def elevenFourProof11 : ShapeUnsat 11 elevenFourShape11 [] := .leaf elevenFourCombo11 (by decide +kernel)

def elevenFourShape12 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (3,0), (4,0)]
private def elevenFourCombo12 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 7),
  (22, .known 2047),
  (19, .known 2046),
  (19, .known 2045),
  (19, .known 2043),
  (19, .known 2039)
]
def elevenFourProof12 : ShapeUnsat 11 elevenFourShape12 [] := .leaf elevenFourCombo12 (by decide +kernel)

def elevenFourShape14 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (4,3)]
private def elevenFourCombo14 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (3, .score 2),
  (3, .score 3),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (270, .known 2047),
  (176, .known 2046),
  (176, .known 2045),
  (176, .known 2043),
  (176, .known 2039)
]
def elevenFourProof14 : ShapeUnsat 11 elevenFourShape14 [] := .leaf elevenFourCombo14 (by decide +kernel)

def elevenFourShape15 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (5,2)]
private def elevenFourCombo15 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (3, .score 2),
  (4, .score 3),
  (4, .score 9),
  (7, .score 10),
  (273, .known 2047),
  (182, .known 2046),
  (182, .known 2045),
  (182, .known 2043),
  (157, .known 2039)
]
def elevenFourProof15 : ShapeUnsat 11 elevenFourShape15 [] := .leaf elevenFourCombo15 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
