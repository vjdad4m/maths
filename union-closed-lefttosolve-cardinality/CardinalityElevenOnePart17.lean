import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape76 : OmissionShape := [(1,0), (4,0), (5,1)]
private def elevenOneCombo76 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof76 : ShapeUnsat 11 elevenOneShape76 [] := .leaf elevenOneCombo76 (by decide +kernel)

def elevenOneShape77 : OmissionShape := [(1,0), (4,0), (6,0)]
private def elevenOneCombo77 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 5),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof77 : ShapeUnsat 11 elevenOneShape77 [] := .leaf elevenOneCombo77 (by decide +kernel)

def elevenOneShape78 : OmissionShape := [(1,0), (4,1), (4,1)]
private def elevenOneCombo78 : ShapeLPCombo 11 := [
  (2, .score 5),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof78 : ShapeUnsat 11 elevenOneShape78 [] := .leaf elevenOneCombo78 (by decide +kernel)

def elevenOneShape79 : OmissionShape := [(1,0), (4,1), (5,0)]
private def elevenOneCombo79 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 6),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof79 : ShapeUnsat 11 elevenOneShape79 [] := .leaf elevenOneCombo79 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
