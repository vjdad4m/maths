import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape67 : OmissionShape := [(1,0), (3,1), (4,2)]
private def elevenOneCombo67 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 9),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof67 : ShapeUnsat 11 elevenOneShape67 [] := .leaf elevenOneCombo67 (by decide +kernel)

def elevenOneShape68 : OmissionShape := [(1,0), (3,1), (5,1)]
private def elevenOneCombo68 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof68 : ShapeUnsat 11 elevenOneShape68 [] := .leaf elevenOneCombo68 (by decide +kernel)

def elevenOneShape69 : OmissionShape := [(1,0), (3,1), (6,0)]
private def elevenOneCombo69 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof69 : ShapeUnsat 11 elevenOneShape69 [] := .leaf elevenOneCombo69 (by decide +kernel)

def elevenOneShape70 : OmissionShape := [(1,0), (3,2), (3,2)]
private def elevenOneCombo70 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 4),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (58, .known 2047),
  (37, .known 2046)
]
def elevenOneProof70 : ShapeUnsat 11 elevenOneShape70 [] := .leaf elevenOneCombo70 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
