import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape161 : OmissionShape := [(1,2), (3,0), (3,2)]
private def elevenOneCombo161 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 2),
  (1, .score 3),
  (1, .score 9),
  (1, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof161 : ShapeUnsat 11 elevenOneShape161 [] := .leaf elevenOneCombo161 (by decide +kernel)

def elevenOneShape162 : OmissionShape := [(1,2), (3,0), (4,1)]
private def elevenOneCombo162 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof162 : ShapeUnsat 11 elevenOneShape162 [] := .leaf elevenOneCombo162 (by decide +kernel)

def elevenOneShape163 : OmissionShape := [(1,2), (3,0), (5,0)]
private def elevenOneCombo163 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof163 : ShapeUnsat 11 elevenOneShape163 [] := .leaf elevenOneCombo163 (by decide +kernel)

def elevenOneShape164 : OmissionShape := [(1,2), (3,1), (3,1)]
private def elevenOneCombo164 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 6),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof164 : ShapeUnsat 11 elevenOneShape164 [] := .leaf elevenOneCombo164 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
