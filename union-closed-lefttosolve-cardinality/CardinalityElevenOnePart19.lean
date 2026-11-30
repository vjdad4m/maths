import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape91 : OmissionShape := [(1,1), (2,0), (2,0), (3,2)]
private def elevenOneCombo91 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof91 : ShapeUnsat 11 elevenOneShape91 [] := .leaf elevenOneCombo91 (by decide +kernel)

def elevenOneShape92 : OmissionShape := [(1,1), (2,0), (2,0), (4,1)]
private def elevenOneCombo92 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof92 : ShapeUnsat 11 elevenOneShape92 [] := .leaf elevenOneCombo92 (by decide +kernel)

def elevenOneShape93 : OmissionShape := [(1,1), (2,0), (2,0), (5,0)]
private def elevenOneCombo93 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 4),
  (1, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof93 : ShapeUnsat 11 elevenOneShape93 [] := .leaf elevenOneCombo93 (by decide +kernel)

def elevenOneShape94 : OmissionShape := [(1,1), (2,0), (2,1), (2,2)]
private def elevenOneCombo94 : ShapeLPCombo 11 := [
  (12, .score 1),
  (7, .score 2),
  (13, .score 6),
  (7, .score 9),
  (6, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof94 : ShapeUnsat 11 elevenOneShape94 [] := .leaf elevenOneCombo94 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
