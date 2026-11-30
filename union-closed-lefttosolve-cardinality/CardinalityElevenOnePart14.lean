import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape63 : OmissionShape := [(1,0), (3,0), (5,2)]
private def elevenOneCombo63 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof63 : ShapeUnsat 11 elevenOneShape63 [] := .leaf elevenOneCombo63 (by decide +kernel)

def elevenOneShape64 : OmissionShape := [(1,0), (3,0), (6,1)]
private def elevenOneCombo64 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 4),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof64 : ShapeUnsat 11 elevenOneShape64 [] := .leaf elevenOneCombo64 (by decide +kernel)

def elevenOneShape65 : OmissionShape := [(1,0), (3,0), (7,0)]
private def elevenOneCombo65 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 4),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof65 : ShapeUnsat 11 elevenOneShape65 [] := .leaf elevenOneCombo65 (by decide +kernel)

def elevenOneShape66 : OmissionShape := [(1,0), (3,1), (3,3)]
private def elevenOneCombo66 : ShapeLPCombo 11 := [
  (2, .score 4),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof66 : ShapeUnsat 11 elevenOneShape66 [] := .leaf elevenOneCombo66 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
