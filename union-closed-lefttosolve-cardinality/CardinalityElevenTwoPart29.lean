import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape136 : OmissionShape := [(1,1), (1,1), (2,1), (3,1)]
private def elevenTwoCombo136 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 6),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof136 : ShapeUnsat 11 elevenTwoShape136 [] := .leaf elevenTwoCombo136 (by decide +kernel)

def elevenTwoShape137 : OmissionShape := [(1,1), (1,1), (2,1), (4,0)]
private def elevenTwoCombo137 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 6),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof137 : ShapeUnsat 11 elevenTwoShape137 [] := .leaf elevenTwoCombo137 (by decide +kernel)

def elevenTwoShape138 : OmissionShape := [(1,1), (1,1), (2,2), (3,0)]
private def elevenTwoCombo138 : ShapeLPCombo 11 := [
  (7, .score 1),
  (7, .score 3),
  (4, .score 6),
  (6, .score 7),
  (7, .score 8),
  (344, .known 2047),
  (312, .known 2046),
  (312, .known 2043)
]
def elevenTwoProof138 : ShapeUnsat 11 elevenTwoShape138 [] := .leaf elevenTwoCombo138 (by decide +kernel)

def elevenTwoShape140 : OmissionShape := [(1,1), (1,1), (3,0), (3,1)]
private def elevenTwoCombo140 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof140 : ShapeUnsat 11 elevenTwoShape140 [] := .leaf elevenTwoCombo140 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
