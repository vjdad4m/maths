import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape96 : OmissionShape := [(1,0), (1,2), (3,0), (3,1)]
private def elevenTwoCombo96 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 10),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof96 : ShapeUnsat 11 elevenTwoShape96 [] := .leaf elevenTwoCombo96 (by decide +kernel)

def elevenTwoShape97 : OmissionShape := [(1,0), (1,2), (3,0), (4,0)]
private def elevenTwoCombo97 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 7),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof97 : ShapeUnsat 11 elevenTwoShape97 [] := .leaf elevenTwoCombo97 (by decide +kernel)

def elevenTwoShape98 : OmissionShape := [(1,0), (1,2), (3,4)]
private def elevenTwoCombo98 : ShapeLPCombo 11 := [
  (7, .union 13 644),
  (9, .union 13 1153),
  (7, .union 14 385),
  (18, .union 14 896),
  (4, .union 14 1029),
  (4, .union 14 1153),
  (8, .union 15 385),
  (9, .union 15 1288),
  (7, .union 133 772),
  (16, .union 133 1281),
  (21, .union 137 769),
  (2, .union 137 1664),
  (13, .union 142 517),
  (17, .union 261 641),
  (6, .union 261 1792),
  (11, .union 270 1544),
  (3, .union 270 1792),
  (14, .union 385 648),
  (10, .union 517 1153),
  (8, .union 641 1033),
  (5, .union 641 1544),
  (8, .union 644 769),
  (4, .union 644 1664),
  (5, .union 648 1281),
  (1, .union 769 1033),
  (4, .union 772 896),
  (8, .union 772 1281),
  (4, .union 776 896),
  (7, .union 776 1153),
  (8, .union 776 1408),
  (19, .union 1029 1408),
  (14, .union 1033 1792),
  (20, .union 1160 1537),
  (20, .union 1284 1664),
  (10, .union 1288 1537),
  (4, .union 1544 1792),
  (2, .score 0),
  (4, .score 2),
  (4, .score 3),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (3, .score 10),
  (245, .known 2047),
  (171, .known 2046),
  (222, .known 2045)
]
def elevenTwoProof98 : ShapeUnsat 11 elevenTwoShape98 [] := .leaf elevenTwoCombo98 (by decide +kernel)

def elevenTwoShape99 : OmissionShape := [(1,0), (1,2), (4,3)]
private def elevenTwoCombo99 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (36, .known 2047),
  (28, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof99 : ShapeUnsat 11 elevenTwoShape99 [] := .leaf elevenTwoCombo99 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
