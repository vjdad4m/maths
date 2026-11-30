import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape84 : OmissionShape := [(1,0), (1,1), (1,1), (3,0), (3,0)]
private def elevenThreeCombo84 : ShapeLPCombo 11 := [
  (2, .score 0),
  (6, .score 2),
  (6, .score 4),
  (6, .score 5),
  (6, .score 8),
  (272, .known 2047),
  (208, .known 2046),
  (248, .known 2045),
  (248, .known 2039)
]
def elevenThreeProof84 : ShapeUnsat 11 elevenThreeShape84 [] := .leaf elevenThreeCombo84 (by decide +kernel)

def elevenThreeShape85 : OmissionShape := [(1,0), (1,1), (1,1), (3,3)]
private def elevenThreeCombo85 : ShapeLPCombo 11 := [
  (1, .score 0),
  (6, .score 2),
  (6, .score 4),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (267, .known 2047),
  (224, .known 2046),
  (243, .known 2045),
  (243, .known 2039)
]
def elevenThreeProof85 : ShapeUnsat 11 elevenThreeShape85 [] := .leaf elevenThreeCombo85 (by decide +kernel)

def elevenThreeShape86 : OmissionShape := [(1,0), (1,1), (1,1), (4,2)]
private def elevenThreeCombo86 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (28, .known 2047),
  (19, .known 2046),
  (25, .known 2045),
  (25, .known 2039)
]
def elevenThreeProof86 : ShapeUnsat 11 elevenThreeShape86 [] := .leaf elevenThreeCombo86 (by decide +kernel)

def elevenThreeShape87 : OmissionShape := [(1,0), (1,1), (1,1), (5,1)]
private def elevenThreeCombo87 : ShapeLPCombo 11 := [
  (1, .score 4),
  (1, .score 10),
  (26, .known 2047),
  (23, .known 2046),
  (24, .known 2045),
  (24, .known 2039)
]
def elevenThreeProof87 : ShapeUnsat 11 elevenThreeShape87 [] := .leaf elevenThreeCombo87 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
