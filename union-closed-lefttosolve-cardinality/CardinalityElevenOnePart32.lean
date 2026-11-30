import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape148 : OmissionShape := [(1,2), (2,0), (3,3)]
private def elevenOneCombo148 : ShapeLPCombo 11 := [
  (10, .score 1),
  (10, .score 2),
  (10, .score 3),
  (5, .score 8),
  (5, .score 9),
  (5, .score 10),
  (500, .known 2047),
  (455, .known 2046)
]
def elevenOneProof148 : ShapeUnsat 11 elevenOneShape148 [] := .leaf elevenOneCombo148 (by decide +kernel)

def elevenOneShape149 : OmissionShape := [(1,2), (2,0), (4,2)]
private def elevenOneCombo149 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof149 : ShapeUnsat 11 elevenOneShape149 [] := .leaf elevenOneCombo149 (by decide +kernel)

def elevenOneShape150 : OmissionShape := [(1,2), (2,0), (5,1)]
private def elevenOneCombo150 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof150 : ShapeUnsat 11 elevenOneShape150 [] := .leaf elevenOneCombo150 (by decide +kernel)

def elevenOneShape151 : OmissionShape := [(1,2), (2,0), (6,0)]
private def elevenOneCombo151 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof151 : ShapeUnsat 11 elevenOneShape151 [] := .leaf elevenOneCombo151 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
