import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape154 : OmissionShape := [(1,1), (1,2), (3,0), (3,0)]
private def elevenTwoCombo154 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (3, .score 4),
  (7, .score 5),
  (7, .score 8),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof154 : ShapeUnsat 11 elevenTwoShape154 [] := .leaf elevenTwoCombo154 (by decide +kernel)

def elevenTwoShape155 : OmissionShape := [(1,1), (1,2), (3,3)]
private def elevenTwoCombo155 : ShapeLPCombo 11 := [
  (9, .score 1),
  (5, .score 3),
  (5, .score 4),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof155 : ShapeUnsat 11 elevenTwoShape155 [] := .leaf elevenTwoCombo155 (by decide +kernel)

def elevenTwoShape156 : OmissionShape := [(1,1), (1,2), (4,2)]
private def elevenTwoCombo156 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof156 : ShapeUnsat 11 elevenTwoShape156 [] := .leaf elevenTwoCombo156 (by decide +kernel)

def elevenTwoShape157 : OmissionShape := [(1,1), (1,2), (5,1)]
private def elevenTwoCombo157 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof157 : ShapeUnsat 11 elevenTwoShape157 [] := .leaf elevenTwoCombo157 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
