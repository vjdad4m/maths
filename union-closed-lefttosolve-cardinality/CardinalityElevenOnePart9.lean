import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape40 : OmissionShape := [(1,0), (2,1), (3,4)]
private def elevenOneCombo40 : ShapeLPCombo 11 := [
  (7, .score 0),
  (16, .score 3),
  (7, .score 7),
  (7, .score 8),
  (7, .score 9),
  (7, .score 10),
  (569, .known 2047),
  (379, .known 2046)
]
def elevenOneProof40 : ShapeUnsat 11 elevenOneShape40 [] := .leaf elevenOneCombo40 (by decide +kernel)

def elevenOneShape41 : OmissionShape := [(1,0), (2,1), (4,3)]
private def elevenOneCombo41 : ShapeLPCombo 11 := [
  (2, .score 3),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof41 : ShapeUnsat 11 elevenOneShape41 [] := .leaf elevenOneCombo41 (by decide +kernel)

def elevenOneShape42 : OmissionShape := [(1,0), (2,1), (5,2)]
private def elevenOneCombo42 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 9),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof42 : ShapeUnsat 11 elevenOneShape42 [] := .leaf elevenOneCombo42 (by decide +kernel)

def elevenOneShape43 : OmissionShape := [(1,0), (2,1), (6,1)]
private def elevenOneCombo43 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 4),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof43 : ShapeUnsat 11 elevenOneShape43 [] := .leaf elevenOneCombo43 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
