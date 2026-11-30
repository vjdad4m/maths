import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape31 : OmissionShape := [(1,0), (1,0), (2,3), (4,0)]
private def elevenTwoCombo31 : ShapeLPCombo 11 := [
  (3, .score 0),
  (4, .score 1),
  (7, .score 4),
  (7, .score 5),
  (7, .score 6),
  (9, .score 7),
  (393, .known 2047),
  (287, .known 2046),
  (284, .known 2045)
]
def elevenTwoProof31 : ShapeUnsat 11 elevenTwoShape31 [] := .leaf elevenTwoCombo31 (by decide +kernel)

def elevenTwoShape32 : OmissionShape := [(1,0), (1,0), (2,4), (3,0)]
private def elevenTwoCombo32 : ShapeLPCombo 11 := [
  (718, .union 19 98),
  (425, .union 19 176),
  (1061, .union 19 1824),
  (1164, .union 19 1920),
  (523, .union 35 147),
  (824, .union 35 194),
  (851, .union 35 1810),
  (1170, .union 35 1858),
  (282, .union 49 131),
  (1270, .union 49 1792),
  (1072, .union 49 1795),
  (512, .union 50 81),
  (345, .union 50 194),
  (1254, .union 50 1795),
  (1616, .union 51 1857),
  (213, .union 67 147),
  (1851, .union 67 1808),
  (696, .union 67 1920),
  (608, .union 67 1921),
  (2112, .union 81 162),
  (179, .union 82 1824),
  (763, .union 82 1920),
  (1170, .union 82 1922),
  (1616, .union 83 1825),
  (1382, .union 97 1824),
  (1242, .union 97 1921),
  (879, .union 98 147),
  (514, .union 98 1794),
  (1616, .union 99 1793),
  (1367, .union 112 145),
  (659, .union 113 1808),
  (1190, .union 131 1809),
  (1896, .union 131 1856),
  (1257, .union 145 1793),
  (852, .union 146 193),
  (441, .union 146 1794),
  (818, .union 146 1795),
  (2624, .union 161 1794),
  (406, .union 163 193),
  (1170, .union 163 1826),
  (40, .union 163 1857),
  (942, .union 176 194),
  (412, .union 177 195),
  (247, .union 177 1825),
  (1366, .union 193 1793),
  (165, .union 195 208),
  (1039, .union 195 1792),
  (476, .union 208 1792),
  (726, .union 208 1856),
  (659, .union 209 1809),
  (1367, .union 224 1792),
  (113, .union 1808 1825),
  (126, .union 1809 1921),
  (319, .union 1810 1857),
  (94, .score 0),
  (167, .score 1),
  (273, .score 4),
  (273, .score 5),
  (273, .score 6),
  (273, .score 7),
  (423, .score 8),
  (19551, .known 2047),
  (15802, .known 2046),
  (14265, .known 2045)
]
def elevenTwoProof32 : ShapeUnsat 11 elevenTwoShape32 [] := .leaf elevenTwoCombo32 (by decide +kernel)

def elevenTwoShape34 : OmissionShape := [(1,0), (1,0), (3,0), (3,0), (3,0)]
private def elevenTwoCombo34 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 2),
  (1, .score 5),
  (1, .score 8),
  (39, .known 2047),
  (21, .known 2046),
  (36, .known 2045)
]
def elevenTwoProof34 : ShapeUnsat 11 elevenTwoShape34 [] := .leaf elevenTwoCombo34 (by decide +kernel)

def elevenTwoShape35 : OmissionShape := [(1,0), (1,0), (3,0), (3,3)]
private def elevenTwoCombo35 : ShapeLPCombo 11 := [
  (3, .score 0),
  (3, .score 1),
  (10, .score 2),
  (6, .score 8),
  (6, .score 9),
  (6, .score 10),
  (393, .known 2047),
  (286, .known 2046),
  (286, .known 2045)
]
def elevenTwoProof35 : ShapeUnsat 11 elevenTwoShape35 [] := .leaf elevenTwoCombo35 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
