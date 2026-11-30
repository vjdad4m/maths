import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape125 : OmissionShape := [(1,1), (3,0), (5,1)]
private def elevenOneCombo125 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 2),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof125 : ShapeUnsat 11 elevenOneShape125 [] := .leaf elevenOneCombo125 (by decide +kernel)

def elevenOneShape126 : OmissionShape := [(1,1), (3,0), (6,0)]
private def elevenOneCombo126 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof126 : ShapeUnsat 11 elevenOneShape126 [] := .leaf elevenOneCombo126 (by decide +kernel)

def elevenOneShape127 : OmissionShape := [(1,1), (3,1), (3,2)]
private def elevenOneCombo127 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 5),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof127 : ShapeUnsat 11 elevenOneShape127 [] := .leaf elevenOneCombo127 (by decide +kernel)

def elevenOneShape128 : OmissionShape := [(1,1), (3,1), (4,1)]
private def elevenOneCombo128 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof128 : ShapeUnsat 11 elevenOneShape128 [] := .leaf elevenOneCombo128 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
