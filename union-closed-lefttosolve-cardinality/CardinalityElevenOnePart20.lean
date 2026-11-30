import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape95 : OmissionShape := [(1,1), (2,0), (2,1), (3,1)]
private def elevenOneCombo95 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 6),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof95 : ShapeUnsat 11 elevenOneShape95 [] := .leaf elevenOneCombo95 (by decide +kernel)

def elevenOneShape96 : OmissionShape := [(1,1), (2,0), (2,1), (4,0)]
private def elevenOneCombo96 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 6),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof96 : ShapeUnsat 11 elevenOneShape96 [] := .leaf elevenOneCombo96 (by decide +kernel)

def elevenOneShape97 : OmissionShape := [(1,1), (2,0), (2,2), (3,0)]
private def elevenOneCombo97 : ShapeLPCombo 11 := [
  (11, .score 1),
  (10, .score 2),
  (5, .score 6),
  (10, .score 7),
  (10, .score 8),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof97 : ShapeUnsat 11 elevenOneShape97 [] := .leaf elevenOneCombo97 (by decide +kernel)

def elevenOneShape99 : OmissionShape := [(1,1), (2,0), (3,0), (3,1)]
private def elevenOneCombo99 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof99 : ShapeUnsat 11 elevenOneShape99 [] := .leaf elevenOneCombo99 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
