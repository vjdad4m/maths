import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape57 : OmissionShape := [(1,0), (1,1), (2,0), (2,1), (3,0)]
private def elevenTwoCombo57 : ShapeLPCombo 11 := [
  (9, .score 2),
  (6, .score 3),
  (9, .score 7),
  (8, .score 8),
  (345, .known 2047),
  (309, .known 2046),
  (314, .known 2045)
]
def elevenTwoProof57 : ShapeUnsat 11 elevenTwoShape57 [] := .leaf elevenTwoCombo57 (by decide +kernel)

def elevenTwoShape59 : OmissionShape := [(1,0), (1,1), (2,0), (3,0), (3,0)]
private def elevenTwoCombo59 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 5),
  (1, .score 8),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof59 : ShapeUnsat 11 elevenTwoShape59 [] := .leaf elevenTwoCombo59 (by decide +kernel)

def elevenTwoShape60 : OmissionShape := [(1,0), (1,1), (2,0), (3,3)]
private def elevenTwoCombo60 : ShapeLPCombo 11 := [
  (4, .score 0),
  (9, .score 2),
  (6, .score 3),
  (5, .score 8),
  (5, .score 9),
  (5, .score 10),
  (371, .known 2047),
  (258, .known 2046),
  (337, .known 2045)
]
def elevenTwoProof60 : ShapeUnsat 11 elevenTwoShape60 [] := .leaf elevenTwoCombo60 (by decide +kernel)

def elevenTwoShape61 : OmissionShape := [(1,0), (1,1), (2,0), (4,2)]
private def elevenTwoCombo61 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (37, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof61 : ShapeUnsat 11 elevenTwoShape61 [] := .leaf elevenTwoCombo61 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
