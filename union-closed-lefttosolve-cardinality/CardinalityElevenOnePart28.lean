import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape129 : OmissionShape := [(1,1), (3,1), (5,0)]
private def elevenOneCombo129 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof129 : ShapeUnsat 11 elevenOneShape129 [] := .leaf elevenOneCombo129 (by decide +kernel)

def elevenOneShape130 : OmissionShape := [(1,1), (3,2), (4,0)]
private def elevenOneCombo130 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof130 : ShapeUnsat 11 elevenOneShape130 [] := .leaf elevenOneCombo130 (by decide +kernel)

def elevenOneShape132 : OmissionShape := [(1,1), (4,0), (4,1)]
private def elevenOneCombo132 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof132 : ShapeUnsat 11 elevenOneShape132 [] := .leaf elevenOneCombo132 (by decide +kernel)

def elevenOneShape133 : OmissionShape := [(1,1), (4,0), (5,0)]
private def elevenOneCombo133 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof133 : ShapeUnsat 11 elevenOneShape133 [] := .leaf elevenOneCombo133 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
