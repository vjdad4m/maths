import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape62 : OmissionShape := [(1,0), (1,1), (2,0), (5,1)]
private def elevenTwoCombo62 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 10),
  (37, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof62 : ShapeUnsat 11 elevenTwoShape62 [] := .leaf elevenTwoCombo62 (by decide +kernel)

def elevenTwoShape63 : OmissionShape := [(1,0), (1,1), (2,0), (6,0)]
private def elevenTwoCombo63 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 5),
  (37, .known 2047),
  (27, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof63 : ShapeUnsat 11 elevenTwoShape63 [] := .leaf elevenTwoCombo63 (by decide +kernel)

def elevenTwoShape64 : OmissionShape := [(1,0), (1,1), (2,1), (2,3)]
private def elevenTwoCombo64 : ShapeLPCombo 11 := [
  (7, .union 7 57),
  (17, .union 7 1080),
  (7, .union 7 1537),
  (12, .union 7 1792),
  (4, .union 38 1281),
  (24, .union 56 263),
  (19, .union 56 518),
  (3, .union 57 261),
  (24, .union 57 1030),
  (7, .union 57 1281),
  (8, .union 57 1792),
  (2, .union 60 312),
  (18, .union 261 1537),
  (14, .union 262 568),
  (2, .union 262 1029),
  (2, .union 262 1031),
  (2, .union 262 1281),
  (3, .union 262 1537),
  (11, .union 289 519),
  (7, .union 289 1080),
  (9, .union 312 517),
  (7, .union 312 1793),
  (7, .union 312 1984),
  (12, .union 517 1793),
  (5, .union 518 769),
  (13, .union 519 1281),
  (19, .union 545 1984),
  (11, .union 568 1537),
  (10, .union 569 769),
  (14, .union 569 1281),
  (2, .union 769 772),
  (21, .union 769 1031),
  (19, .union 1029 1057),
  (6, .score 2),
  (6, .score 5),
  (3, .score 8),
  (3, .score 9),
  (3, .score 10),
  (230, .known 2047),
  (201, .known 2046),
  (209, .known 2045)
]
def elevenTwoProof64 : ShapeUnsat 11 elevenTwoShape64 [] := .leaf elevenTwoCombo64 (by decide +kernel)

def elevenTwoShape65 : OmissionShape := [(1,0), (1,1), (2,1), (3,2)]
private def elevenTwoCombo65 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 5),
  (1, .score 9),
  (1, .score 10),
  (37, .known 2047),
  (26, .known 2046),
  (33, .known 2045)
]
def elevenTwoProof65 : ShapeUnsat 11 elevenTwoShape65 [] := .leaf elevenTwoCombo65 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
