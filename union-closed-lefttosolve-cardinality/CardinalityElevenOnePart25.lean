import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape116 : OmissionShape := [(1,1), (2,2), (4,1)]
private def elevenOneCombo116 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof116 : ShapeUnsat 11 elevenOneShape116 [] := .leaf elevenOneCombo116 (by decide +kernel)

def elevenOneShape117 : OmissionShape := [(1,1), (2,2), (5,0)]
private def elevenOneCombo117 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof117 : ShapeUnsat 11 elevenOneShape117 [] := .leaf elevenOneCombo117 (by decide +kernel)

def elevenOneShape118 : OmissionShape := [(1,1), (2,3), (3,1)]
private def elevenOneCombo118 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof118 : ShapeUnsat 11 elevenOneShape118 [] := .leaf elevenOneCombo118 (by decide +kernel)

def elevenOneShape119 : OmissionShape := [(1,1), (2,3), (4,0)]
private def elevenOneCombo119 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof119 : ShapeUnsat 11 elevenOneShape119 [] := .leaf elevenOneCombo119 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
