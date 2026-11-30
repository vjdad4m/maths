import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape104 : OmissionShape := [(1,1), (2,0), (6,1)]
private def elevenOneCombo104 : ShapeLPCombo 11 := [
  (2, .score 1),
  (1, .score 2),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof104 : ShapeUnsat 11 elevenOneShape104 [] := .leaf elevenOneCombo104 (by decide +kernel)

def elevenOneShape105 : OmissionShape := [(1,1), (2,0), (7,0)]
private def elevenOneCombo105 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 4),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof105 : ShapeUnsat 11 elevenOneShape105 [] := .leaf elevenOneCombo105 (by decide +kernel)

def elevenOneShape106 : OmissionShape := [(1,1), (2,1), (2,1), (2,1)]
private def elevenOneCombo106 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 7),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof106 : ShapeUnsat 11 elevenOneShape106 [] := .leaf elevenOneCombo106 (by decide +kernel)

def elevenOneShape107 : OmissionShape := [(1,1), (2,1), (2,1), (3,0)]
private def elevenOneCombo107 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 7),
  (1, .score 8),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof107 : ShapeUnsat 11 elevenOneShape107 [] := .leaf elevenOneCombo107 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
