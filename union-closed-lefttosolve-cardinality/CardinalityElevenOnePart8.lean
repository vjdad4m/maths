import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape35 : OmissionShape := [(1,0), (2,1), (2,1), (4,0)]
private def elevenOneCombo35 : ShapeLPCombo 11 := [
  (1, .score 3),
  (2, .score 6),
  (2, .score 7),
  (51, .known 2047),
  (45, .known 2046)
]
def elevenOneProof35 : ShapeUnsat 11 elevenOneShape35 [] := .leaf elevenOneCombo35 (by decide +kernel)

def elevenOneShape36 : OmissionShape := [(1,0), (2,1), (2,2), (3,0)]
private def elevenOneCombo36 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (1, .score 7),
  (1, .score 8),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof36 : ShapeUnsat 11 elevenOneShape36 [] := .leaf elevenOneCombo36 (by decide +kernel)

def elevenOneShape38 : OmissionShape := [(1,0), (2,1), (3,0), (3,1)]
private def elevenOneCombo38 : ShapeLPCombo 11 := [
  (2, .score 3),
  (1, .score 4),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof38 : ShapeUnsat 11 elevenOneShape38 [] := .leaf elevenOneCombo38 (by decide +kernel)

def elevenOneShape39 : OmissionShape := [(1,0), (2,1), (3,0), (4,0)]
private def elevenOneCombo39 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof39 : ShapeUnsat 11 elevenOneShape39 [] := .leaf elevenOneCombo39 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
