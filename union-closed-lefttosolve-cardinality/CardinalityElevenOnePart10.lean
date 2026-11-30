import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape44 : OmissionShape := [(1,0), (2,1), (7,0)]
private def elevenOneCombo44 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 4),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof44 : ShapeUnsat 11 elevenOneShape44 [] := .leaf elevenOneCombo44 (by decide +kernel)

def elevenOneShape46 : OmissionShape := [(1,0), (2,2), (3,0), (3,0)]
private def elevenOneCombo46 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (1, .score 8),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof46 : ShapeUnsat 11 elevenOneShape46 [] := .leaf elevenOneCombo46 (by decide +kernel)

def elevenOneShape47 : OmissionShape := [(1,0), (2,2), (3,3)]
private def elevenOneCombo47 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (52, .known 2047),
  (43, .known 2046)
]
def elevenOneProof47 : ShapeUnsat 11 elevenOneShape47 [] := .leaf elevenOneCombo47 (by decide +kernel)

def elevenOneShape48 : OmissionShape := [(1,0), (2,2), (4,2)]
private def elevenOneCombo48 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 3),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (58, .known 2047),
  (37, .known 2046)
]
def elevenOneProof48 : ShapeUnsat 11 elevenOneShape48 [] := .leaf elevenOneCombo48 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
