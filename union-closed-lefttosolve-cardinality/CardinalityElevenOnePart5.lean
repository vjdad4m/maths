import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape22 : OmissionShape := [(1,0), (2,0), (3,0), (4,1)]
private def elevenOneCombo22 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof22 : ShapeUnsat 11 elevenOneShape22 [] := .leaf elevenOneCombo22 (by decide +kernel)

def elevenOneShape23 : OmissionShape := [(1,0), (2,0), (3,0), (5,0)]
private def elevenOneCombo23 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof23 : ShapeUnsat 11 elevenOneShape23 [] := .leaf elevenOneCombo23 (by decide +kernel)

def elevenOneShape24 : OmissionShape := [(1,0), (2,0), (3,1), (3,1)]
private def elevenOneCombo24 : ShapeLPCombo 11 := [
  (1, .score 1),
  (2, .score 6),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof24 : ShapeUnsat 11 elevenOneShape24 [] := .leaf elevenOneCombo24 (by decide +kernel)

def elevenOneShape25 : OmissionShape := [(1,0), (2,0), (3,1), (4,0)]
private def elevenOneCombo25 : ShapeLPCombo 11 := [
  (2, .score 6),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof25 : ShapeUnsat 11 elevenOneShape25 [] := .leaf elevenOneCombo25 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
