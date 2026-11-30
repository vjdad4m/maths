import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenThreeShape54 : OmissionShape := [(1,0), (1,0), (1,2), (2,0), (4,0)]
private def elevenThreeCombo54 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 1),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (7, .score 7),
  (286, .known 2047),
  (214, .known 2046),
  (214, .known 2045),
  (260, .known 2043)
]
def elevenThreeProof54 : ShapeUnsat 11 elevenThreeShape54 [] := .leaf elevenThreeCombo54 (by decide +kernel)

def elevenThreeShape55 : OmissionShape := [(1,0), (1,0), (1,2), (2,1), (2,1)]
private def elevenThreeCombo55 : ShapeLPCombo 11 := [
  (4, .union 11 226),
  (11, .union 11 1041),
  (6, .union 11 1042),
  (4, .union 11 1793),
  (9, .union 11 1808),
  (6, .union 19 137),
  (4, .union 19 227),
  (15, .union 19 232),
  (3, .union 19 1248),
  (4, .union 19 1793),
  (3, .union 19 1920),
  (22, .union 25 1793),
  (17, .union 26 1800),
  (14, .union 27 227),
  (13, .union 28 224),
  (10, .union 28 1794),
  (2, .union 28 1795),
  (26, .union 29 225),
  (13, .union 30 131),
  (6, .union 30 1034),
  (16, .union 31 1795),
  (9, .union 131 1794),
  (5, .union 137 1033),
  (5, .union 138 240),
  (11, .union 145 1795),
  (6, .union 146 1033),
  (23, .union 224 1027),
  (12, .union 225 1794),
  (21, .union 226 1792),
  (7, .union 226 1793),
  (5, .union 227 1792),
  (8, .union 227 1808),
  (2, .union 232 1795),
  (10, .union 240 1792),
  (2, .union 240 1793),
  (1, .score 0),
  (1, .score 1),
  (3, .score 3),
  (3, .score 4),
  (5, .score 7),
  (5, .score 10),
  (185, .known 2047),
  (157, .known 2046),
  (141, .known 2045),
  (168, .known 2043)
]
def elevenThreeProof55 : ShapeUnsat 11 elevenThreeShape55 [] := .leaf elevenThreeCombo55 (by decide +kernel)

def elevenThreeShape56 : OmissionShape := [(1,0), (1,0), (1,2), (2,1), (3,0)]
private def elevenThreeCombo56 : ShapeLPCombo 11 := [
  (22, .score 0),
  (22, .score 1),
  (48, .score 3),
  (48, .score 4),
  (72, .score 7),
  (48, .score 8),
  (2859, .known 2047),
  (2141, .known 2046),
  (2141, .known 2045),
  (2599, .known 2043)
]
def elevenThreeProof56 : ShapeUnsat 11 elevenThreeShape56 [] := .leaf elevenThreeCombo56 (by decide +kernel)

def elevenThreeShape58 : OmissionShape := [(1,0), (1,0), (1,2), (3,0), (3,0)]
private def elevenThreeCombo58 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 1),
  (5, .score 3),
  (5, .score 4),
  (6, .score 5),
  (6, .score 8),
  (272, .known 2047),
  (228, .known 2046),
  (228, .known 2045),
  (248, .known 2043)
]
def elevenThreeProof58 : ShapeUnsat 11 elevenThreeShape58 [] := .leaf elevenThreeCombo58 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
