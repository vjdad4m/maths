import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxRecDepth 45000
set_option maxHeartbeats 14000000

def elevenTwoShape45 : OmissionShape := [(1,0), (1,0), (4,0), (5,0)]
private def elevenTwoCombo45 : ShapeLPCombo 11 := [
  (1, .score 2),
  (2, .score 6),
  (34, .known 2047),
  (31, .known 2046),
  (31, .known 2045)
]
def elevenTwoProof45 : ShapeUnsat 11 elevenTwoShape45 [] := .leaf elevenTwoCombo45 (by decide +kernel)

def elevenTwoShape46 : OmissionShape := [(1,0), (1,0), (4,5)]
private def elevenTwoCombo46 : ShapeLPCombo 11 := [
  (8, .union 67 896),
  (20, .union 67 1537),
  (20, .union 131 1216),
  (8, .union 131 1281),
  (8, .union 194 1090),
  (13, .union 194 1282),
  (14, .union 259 641),
  (14, .union 259 1089),
  (13, .union 321 1027),
  (14, .union 321 1153),
  (7, .union 322 578),
  (14, .union 322 769),
  (13, .union 385 1154),
  (2, .union 385 1216),
  (13, .union 385 1792),
  (9, .union 386 515),
  (12, .union 386 704),
  (13, .union 448 769),
  (8, .union 448 1537),
  (9, .union 515 704),
  (9, .union 515 1154),
  (13, .union 577 770),
  (6, .union 577 1281),
  (8, .union 577 1538),
  (14, .union 578 1027),
  (14, .union 641 1089),
  (8, .union 770 1282),
  (13, .union 896 1281),
  (13, .union 1090 1664),
  (13, .union 1153 1538),
  (8, .union 1664 1792),
  (3, .score 0),
  (4, .score 1),
  (4, .score 6),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (4, .score 10),
  (267, .known 2047),
  (186, .known 2046),
  (167, .known 2045)
]
def elevenTwoProof46 : ShapeUnsat 11 elevenTwoShape46 [] := .leaf elevenTwoCombo46 (by decide +kernel)

def elevenTwoShape47 : OmissionShape := [(1,0), (1,0), (5,4)]
private def elevenTwoCombo47 : ShapeLPCombo 11 := [
  (1, .score 1),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (41, .known 2047),
  (33, .known 2046),
  (22, .known 2045)
]
def elevenTwoProof47 : ShapeUnsat 11 elevenTwoShape47 [] := .leaf elevenTwoCombo47 (by decide +kernel)

def elevenTwoShape48 : OmissionShape := [(1,0), (1,0), (6,3)]
private def elevenTwoCombo48 : ShapeLPCombo 11 := [
  (1, .score 0),
  (1, .score 1),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (45, .known 2047),
  (22, .known 2046),
  (29, .known 2045)
]
def elevenTwoProof48 : ShapeUnsat 11 elevenTwoShape48 [] := .leaf elevenTwoCombo48 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
