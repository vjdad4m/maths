import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape27 : OmissionShape := [(1,0), (2,0), (4,0), (4,0)]
private def elevenOneCombo27 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof27 : ShapeUnsat 11 elevenOneShape27 [] := .leaf elevenOneCombo27 (by decide +kernel)

def elevenOneShape28 : OmissionShape := [(1,0), (2,0), (4,4)]
private def elevenOneCombo28 : ShapeLPCombo 11 := [
  (6, .score 0),
  (15, .score 1),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (8, .score 10),
  (559, .known 2047),
  (390, .known 2046)
]
def elevenOneProof28 : ShapeUnsat 11 elevenOneShape28 [] := .leaf elevenOneCombo28 (by decide +kernel)

def elevenOneShape29 : OmissionShape := [(1,0), (2,0), (5,3)]
private def elevenOneCombo29 : ShapeLPCombo 11 := [
  (2, .score 1),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (52, .known 2047),
  (43, .known 2046)
]
def elevenOneProof29 : ShapeUnsat 11 elevenOneShape29 [] := .leaf elevenOneCombo29 (by decide +kernel)

def elevenOneShape30 : OmissionShape := [(1,0), (2,0), (6,2)]
private def elevenOneCombo30 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 9),
  (1, .score 10),
  (52, .known 2047),
  (43, .known 2046)
]
def elevenOneProof30 : ShapeUnsat 11 elevenOneShape30 [] := .leaf elevenOneCombo30 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
