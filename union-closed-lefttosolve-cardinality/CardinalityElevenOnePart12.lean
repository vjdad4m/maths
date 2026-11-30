import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenOneShape53 : OmissionShape := [(1,0), (2,3), (4,1)]
private def elevenOneCombo53 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (2, .score 10),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof53 : ShapeUnsat 11 elevenOneShape53 [] := .leaf elevenOneCombo53 (by decide +kernel)

def elevenOneShape54 : OmissionShape := [(1,0), (2,3), (5,0)]
private def elevenOneCombo54 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (2, .score 6),
  (55, .known 2047),
  (40, .known 2046)
]
def elevenOneProof54 : ShapeUnsat 11 elevenOneShape54 [] := .leaf elevenOneCombo54 (by decide +kernel)

def elevenOneShape55 : OmissionShape := [(1,0), (2,4), (3,1)]
private def elevenOneCombo55 : ShapeLPCombo 11 := [
  (39, .union 25 1936),
  (6, .union 41 112),
  (5, .union 41 1928),
  (27, .union 41 1984),
  (35, .union 49 1921),
  (4, .union 49 1984),
  (35, .union 56 81),
  (39, .union 73 1920),
  (4, .union 81 104),
  (14, .union 88 97),
  (5, .union 88 112),
  (16, .union 88 1920),
  (25, .union 97 1920),
  (31, .union 104 1952),
  (24, .union 112 1928),
  (10, .union 1921 1928),
  (8, .union 1952 1984),
  (4, .score 0),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (5, .score 6),
  (11, .score 10),
  (384, .known 2047),
  (256, .known 2046)
]
def elevenOneProof55 : ShapeUnsat 11 elevenOneShape55 [] := .leaf elevenOneCombo55 (by decide +kernel)

def elevenOneShape56 : OmissionShape := [(1,0), (2,4), (4,0)]
private def elevenOneCombo56 : ShapeLPCombo 11 := [
  (47, .score 0),
  (77, .score 3),
  (77, .score 4),
  (77, .score 5),
  (77, .score 6),
  (145, .score 7),
  (5493, .known 2047),
  (4008, .known 2046)
]
def elevenOneProof56 : ShapeUnsat 11 elevenOneShape56 [] := .leaf elevenOneCombo56 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
