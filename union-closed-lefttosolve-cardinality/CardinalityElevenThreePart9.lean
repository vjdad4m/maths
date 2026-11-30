import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape40 : OmissionShape := [(1,0), (1,0), (1,1), (2,1), (3,1)]
private def elevenThreeCombo40 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (1, .score 10),
  (29, .known 2047),
  (18, .known 2046),
  (25, .known 2045),
  (26, .known 2043)
]
def elevenThreeProof40 : ShapeUnsat 11 elevenThreeShape40 [] := .leaf elevenThreeCombo40 (by decide +kernel)

def elevenThreeShape41 : OmissionShape := [(1,0), (1,0), (1,1), (2,1), (4,0)]
private def elevenThreeCombo41 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (1, .score 7),
  (29, .known 2047),
  (25, .known 2046),
  (17, .known 2045),
  (26, .known 2043)
]
def elevenThreeProof41 : ShapeUnsat 11 elevenThreeShape41 [] := .leaf elevenThreeCombo41 (by decide +kernel)

def elevenThreeShape42 : OmissionShape := [(1,0), (1,0), (1,1), (2,2), (3,0)]
private def elevenThreeCombo42 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (7, .score 3),
  (5, .score 6),
  (5, .score 7),
  (5, .score 8),
  (286, .known 2047),
  (214, .known 2046),
  (214, .known 2045),
  (260, .known 2043)
]
def elevenThreeProof42 : ShapeUnsat 11 elevenThreeShape42 [] := .leaf elevenThreeCombo42 (by decide +kernel)

def elevenThreeShape44 : OmissionShape := [(1,0), (1,0), (1,1), (3,0), (3,1)]
private def elevenThreeCombo44 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (29, .known 2047),
  (19, .known 2046),
  (22, .known 2045),
  (27, .known 2043)
]
def elevenThreeProof44 : ShapeUnsat 11 elevenThreeShape44 [] := .leaf elevenThreeCombo44 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
