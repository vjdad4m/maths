import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape79 : OmissionShape := [(1,0), (1,1), (1,1), (2,0), (3,1)]
private def elevenThreeCombo79 : ShapeLPCombo 11 := [
  (1, .score 0),
  (6, .score 2),
  (6, .score 4),
  (4, .score 5),
  (7, .score 10),
  (266, .known 2047),
  (225, .known 2046),
  (242, .known 2045),
  (242, .known 2039)
]
def elevenThreeProof79 : ShapeUnsat 11 elevenThreeShape79 [] := .leaf elevenThreeCombo79 (by decide +kernel)

def elevenThreeShape80 : OmissionShape := [(1,0), (1,1), (1,1), (2,0), (4,0)]
private def elevenThreeCombo80 : ShapeLPCombo 11 := [
  (7, .score 2),
  (7, .score 4),
  (4, .score 5),
  (6, .score 7),
  (262, .known 2047),
  (238, .known 2046),
  (238, .known 2045),
  (238, .known 2039)
]
def elevenThreeProof80 : ShapeUnsat 11 elevenThreeShape80 [] := .leaf elevenThreeCombo80 (by decide +kernel)

def elevenThreeShape81 : OmissionShape := [(1,0), (1,1), (1,1), (2,1), (2,1)]
private def elevenThreeCombo81 : ShapeLPCombo 11 := [
  (2, .score 0),
  (6, .score 2),
  (6, .score 4),
  (6, .score 7),
  (6, .score 10),
  (274, .known 2047),
  (202, .known 2046),
  (249, .known 2045),
  (249, .known 2039)
]
def elevenThreeProof81 : ShapeUnsat 11 elevenThreeShape81 [] := .leaf elevenThreeCombo81 (by decide +kernel)

def elevenThreeShape82 : OmissionShape := [(1,0), (1,1), (1,1), (2,1), (3,0)]
private def elevenThreeCombo82 : ShapeLPCombo 11 := [
  (2, .score 0),
  (6, .score 2),
  (6, .score 4),
  (6, .score 7),
  (5, .score 8),
  (273, .known 2047),
  (207, .known 2046),
  (248, .known 2045),
  (248, .known 2039)
]
def elevenThreeProof82 : ShapeUnsat 11 elevenThreeShape82 [] := .leaf elevenThreeCombo82 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
