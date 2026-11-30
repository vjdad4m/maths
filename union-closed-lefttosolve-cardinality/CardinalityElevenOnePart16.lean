import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape71 : OmissionShape := [(1,0), (3,2), (4,1)]
private def elevenOneCombo71 : ShapeLPCombo 11 := [
  (2, .score 4),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof71 : ShapeUnsat 11 elevenOneShape71 [] := .leaf elevenOneCombo71 (by decide +kernel)

def elevenOneShape72 : OmissionShape := [(1,0), (3,2), (5,0)]
private def elevenOneCombo72 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof72 : ShapeUnsat 11 elevenOneShape72 [] := .leaf elevenOneCombo72 (by decide +kernel)

def elevenOneShape73 : OmissionShape := [(1,0), (3,3), (4,0)]
private def elevenOneCombo73 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (2, .score 7),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof73 : ShapeUnsat 11 elevenOneShape73 [] := .leaf elevenOneCombo73 (by decide +kernel)

def elevenOneShape75 : OmissionShape := [(1,0), (4,0), (4,2)]
private def elevenOneCombo75 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 9),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof75 : ShapeUnsat 11 elevenOneShape75 [] := .leaf elevenOneCombo75 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
