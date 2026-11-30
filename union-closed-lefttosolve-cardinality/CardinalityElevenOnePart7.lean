import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape31 : OmissionShape := [(1,0), (2,0), (7,1)]
private def elevenOneCombo31 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 3),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof31 : ShapeUnsat 11 elevenOneShape31 [] := .leaf elevenOneCombo31 (by decide +kernel)

def elevenOneShape32 : OmissionShape := [(1,0), (2,0), (8,0)]
private def elevenOneCombo32 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 3),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof32 : ShapeUnsat 11 elevenOneShape32 [] := .leaf elevenOneCombo32 (by decide +kernel)

def elevenOneShape33 : OmissionShape := [(1,0), (2,1), (2,1), (2,2)]
private def elevenOneCombo33 : ShapeLPCombo 11 := [
  (5, .score 0),
  (14, .score 3),
  (14, .score 6),
  (9, .score 9),
  (9, .score 10),
  (548, .known 2047),
  (403, .known 2046)
]
def elevenOneProof33 : ShapeUnsat 11 elevenOneShape33 [] := .leaf elevenOneCombo33 (by decide +kernel)

def elevenOneShape34 : OmissionShape := [(1,0), (2,1), (2,1), (3,1)]
private def elevenOneCombo34 : ShapeLPCombo 11 := [
  (1, .score 3),
  (2, .score 6),
  (2, .score 10),
  (51, .known 2047),
  (45, .known 2046)
]
def elevenOneProof34 : ShapeUnsat 11 elevenOneShape34 [] := .leaf elevenOneCombo34 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
