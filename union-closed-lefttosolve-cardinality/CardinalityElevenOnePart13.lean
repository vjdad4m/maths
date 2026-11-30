import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape59 : OmissionShape := [(1,0), (3,0), (3,0), (3,1)]
private def elevenOneCombo59 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 10),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof59 : ShapeUnsat 11 elevenOneShape59 [] := .leaf elevenOneCombo59 (by decide +kernel)

def elevenOneShape60 : OmissionShape := [(1,0), (3,0), (3,0), (4,0)]
private def elevenOneCombo60 : ShapeLPCombo 11 := [
  (2, .score 1),
  (2, .score 7),
  (50, .known 2047),
  (45, .known 2046)
]
def elevenOneProof60 : ShapeUnsat 11 elevenOneShape60 [] := .leaf elevenOneCombo60 (by decide +kernel)

def elevenOneShape61 : OmissionShape := [(1,0), (3,0), (3,4)]
private def elevenOneCombo61 : ShapeLPCombo 11 := [
  (5, .score 0),
  (15, .score 1),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (8, .score 10),
  (553, .known 2047),
  (396, .known 2046)
]
def elevenOneProof61 : ShapeUnsat 11 elevenOneShape61 [] := .leaf elevenOneCombo61 (by decide +kernel)

def elevenOneShape62 : OmissionShape := [(1,0), (3,0), (4,3)]
private def elevenOneCombo62 : ShapeLPCombo 11 := [
  (2, .score 1),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof62 : ShapeUnsat 11 elevenOneShape62 [] := .leaf elevenOneCombo62 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
