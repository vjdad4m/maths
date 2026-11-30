import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape23 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (5,0)]
private def elevenThreeCombo23 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 6),
  (26, .known 2047),
  (24, .known 2046),
  (24, .known 2045),
  (24, .known 2043)
]
def elevenThreeProof23 : ShapeUnsat 11 elevenThreeShape23 [] := .leaf elevenThreeCombo23 (by decide +kernel)

def elevenThreeShape24 : OmissionShape := [(1,0), (1,0), (1,0), (3,1), (3,1)]
private def elevenThreeCombo24 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 10),
  (28, .known 2047),
  (24, .known 2046),
  (24, .known 2045),
  (21, .known 2043)
]
def elevenThreeProof24 : ShapeUnsat 11 elevenThreeShape24 [] := .leaf elevenThreeCombo24 (by decide +kernel)

def elevenThreeShape25 : OmissionShape := [(1,0), (1,0), (1,0), (3,1), (4,0)]
private def elevenThreeCombo25 : ShapeLPCombo 11 := [
  (1, .score 6),
  (1, .score 7),
  (28, .known 2047),
  (23, .known 2046),
  (23, .known 2045),
  (23, .known 2043)
]
def elevenThreeProof25 : ShapeUnsat 11 elevenThreeShape25 [] := .leaf elevenThreeCombo25 (by decide +kernel)

def elevenThreeShape27 : OmissionShape := [(1,0), (1,0), (1,0), (4,0), (4,0)]
private def elevenThreeCombo27 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 7),
  (27, .known 2047),
  (25, .known 2046),
  (21, .known 2045),
  (25, .known 2043)
]
def elevenThreeProof27 : ShapeUnsat 11 elevenThreeShape27 [] := .leaf elevenThreeCombo27 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
