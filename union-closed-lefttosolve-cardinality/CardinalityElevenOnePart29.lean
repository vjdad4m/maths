import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape134 : OmissionShape := [(1,1), (4,5)]
private def elevenOneCombo134 : ShapeLPCombo 11 := [
  (13, .score 1),
  (6, .score 6),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (6, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof134 : ShapeUnsat 11 elevenOneShape134 [] := .leaf elevenOneCombo134 (by decide +kernel)

def elevenOneShape135 : OmissionShape := [(1,1), (5,4)]
private def elevenOneCombo135 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof135 : ShapeUnsat 11 elevenOneShape135 [] := .leaf elevenOneCombo135 (by decide +kernel)

def elevenOneShape136 : OmissionShape := [(1,1), (6,3)]
private def elevenOneCombo136 : ShapeLPCombo 11 := [
  (2, .score 1),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof136 : ShapeUnsat 11 elevenOneShape136 [] := .leaf elevenOneCombo136 (by decide +kernel)

def elevenOneShape137 : OmissionShape := [(1,1), (7,2)]
private def elevenOneCombo137 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof137 : ShapeUnsat 11 elevenOneShape137 [] := .leaf elevenOneCombo137 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
