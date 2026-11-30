import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape158 : OmissionShape := [(1,1), (1,2), (6,0)]
private def elevenTwoCombo158 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2043)
]
def elevenTwoProof158 : ShapeUnsat 11 elevenTwoShape158 [] := .leaf elevenTwoCombo158 (by decide +kernel)

def elevenTwoShape159 : OmissionShape := [(1,1), (1,3), (2,0), (2,1)]
private def elevenTwoCombo159 : ShapeLPCombo 11 := [
  (11, .union 11 216),
  (23, .union 11 224),
  (5, .union 19 60),
  (20, .union 19 200),
  (9, .union 19 1792),
  (2, .union 26 60),
  (1, .union 26 208),
  (7, .union 26 1792),
  (7, .union 26 1800),
  (2, .union 35 56),
  (11, .union 35 208),
  (2, .union 35 232),
  (19, .union 35 1808),
  (20, .union 43 240),
  (7, .union 51 194),
  (13, .union 51 224),
  (12, .union 56 195),
  (2, .union 56 1048),
  (7, .union 56 1792),
  (12, .union 56 1794),
  (7, .union 60 1027),
  (4, .union 60 1048),
  (9, .union 60 1216),
  (5, .union 60 1794),
  (9, .union 60 1824),
  (12, .union 194 1824),
  (7, .union 195 1048),
  (3, .union 195 1792),
  (16, .union 200 1808),
  (24, .union 208 1800),
  (4, .union 216 1048),
  (1, .union 216 1216),
  (8, .union 216 1824),
  (22, .union 232 1792),
  (3, .union 240 1800),
  (9, .union 1027 1824),
  (4, .union 1216 1800),
  (4, .union 1216 1808),
  (5, .score 1),
  (2, .score 3),
  (2, .score 4),
  (2, .score 5),
  (4, .score 6),
  (5, .score 10),
  (225, .known 2047),
  (205, .known 2046),
  (205, .known 2043)
]
def elevenTwoProof159 : ShapeUnsat 11 elevenTwoShape159 [] := .leaf elevenTwoCombo159 (by decide +kernel)

def elevenTwoShape160 : OmissionShape := [(1,1), (1,3), (2,0), (3,0)]
private def elevenTwoCombo160 : ShapeLPCombo 11 := [
  (12, .union 11 224),
  (2, .union 11 1792),
  (19, .union 11 1824),
  (8, .union 19 43),
  (2, .union 19 208),
  (17, .union 19 240),
  (3, .union 19 1800),
  (2, .union 19 1808),
  (4, .union 27 200),
  (13, .union 27 1792),
  (11, .union 35 60),
  (21, .union 35 200),
  (3, .union 43 194),
  (6, .union 43 1824),
  (17, .union 51 1808),
  (24, .union 56 1794),
  (6, .union 56 1984),
  (15, .union 60 1795),
  (9, .union 60 1824),
  (16, .union 194 1984),
  (13, .union 195 1800),
  (9, .union 195 1832),
  (8, .union 200 1824),
  (12, .union 208 1795),
  (20, .union 208 1800),
  (19, .union 216 1792),
  (6, .union 224 1800),
  (16, .union 224 1808),
  (19, .union 232 1792),
  (1, .union 240 1832),
  (7, .union 1808 1832),
  (6, .union 1832 1984),
  (5, .score 1),
  (2, .score 3),
  (2, .score 4),
  (2, .score 5),
  (4, .score 6),
  (4, .score 8),
  (224, .known 2047),
  (204, .known 2046),
  (204, .known 2043)
]
def elevenTwoProof160 : ShapeUnsat 11 elevenTwoShape160 [] := .leaf elevenTwoCombo160 (by decide +kernel)

def elevenTwoShape162 : OmissionShape := [(1,1), (1,3), (3,2)]
private def elevenTwoCombo162 : ShapeLPCombo 11 := [
  (8, .score 1),
  (4, .score 3),
  (4, .score 4),
  (4, .score 5),
  (5, .score 9),
  (5, .score 10),
  (344, .known 2047),
  (313, .known 2046),
  (313, .known 2043)
]
def elevenTwoProof162 : ShapeUnsat 11 elevenTwoShape162 [] := .leaf elevenTwoCombo162 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
