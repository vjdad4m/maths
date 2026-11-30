import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape138 : OmissionShape := [(1,0), (1,0), (2,0), (6,0)]
private def tenLeafCombo138 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (11, .union 13 1008),
  (10, .union 13 1010),
  (17, .union 14 1009),
  (13, .union 15 1008),
  (1, .score 0),
  (1, .score 1),
  (16, .score 2),
  (17, .score 4),
  (304, .known 1023),
  (299, .known 1022),
  (278, .known 1021)
]
def tenLeafProof138 : ShapeUnsat 10 tenLeafShape138 [] := .leaf tenLeafCombo138 (by decide +kernel)

def tenLeafShape139 : OmissionShape := [(1,0), (1,0), (2,1), (2,3)]
private def tenLeafCombo139 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (5, .union 19 515),
  (5, .union 28 385),
  (29, .union 28 769),
  (22, .union 28 770),
  (11, .union 29 131),
  (16, .union 29 386),
  (8, .union 29 540),
  (8, .union 30 284),
  (27, .union 30 641),
  (23, .union 131 156),
  (5, .union 156 259),
  (16, .union 259 896),
  (13, .union 259 992),
  (14, .union 284 540),
  (7, .union 284 770),
  (3, .union 385 540),
  (21, .union 385 642),
  (13, .union 386 515),
  (16, .union 515 992),
  (2, .union 540 641),
  (2, .union 540 642),
  (6, .union 642 896),
  (4, .score 0),
  (4, .score 1),
  (8, .score 4),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (288, .known 1023),
  (191, .known 1022),
  (191, .known 1021)
]
def tenLeafProof139 : ShapeUnsat 10 tenLeafShape139 [] := .leaf tenLeafCombo139 (by decide +kernel)

def tenLeafShape140 : OmissionShape := [(1,0), (1,0), (2,1), (3,2)]
private def tenLeafCombo140 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (6, .union 19 992),
  (29, .union 28 259),
  (15, .union 28 992),
  (20, .union 29 259),
  (8, .union 29 769),
  (3, .union 30 259),
  (18, .union 30 515),
  (8, .union 30 770),
  (12, .union 515 992),
  (3, .score 0),
  (3, .score 1),
  (12, .score 4),
  (6, .score 8),
  (9, .score 9),
  (329, .known 1023),
  (244, .known 1022),
  (244, .known 1021)
]
def tenLeafProof140 : ShapeUnsat 10 tenLeafShape140 [] := .leaf tenLeafCombo140 (by decide +kernel)

def tenLeafShape141 : OmissionShape := [(1,0), (1,0), (2,1), (4,1)]
private def tenLeafCombo141 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (6, .union 19 994),
  (27, .union 28 992),
  (7, .union 29 515),
  (1, .union 29 994),
  (7, .union 30 992),
  (18, .union 30 994),
  (5, .union 993 994),
  (2, .score 0),
  (1, .score 1),
  (15, .score 4),
  (15, .score 9),
  (336, .known 1023),
  (231, .known 1022),
  (294, .known 1021)
]
def tenLeafProof141 : ShapeUnsat 10 tenLeafShape141 [] := .leaf tenLeafCombo141 (by decide +kernel)

def tenLeafShape142 : OmissionShape := [(1,0), (1,0), (2,1), (5,0)]
private def tenLeafCombo142 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (8, .union 19 994),
  (25, .union 28 992),
  (14, .union 29 994),
  (6, .union 30 992),
  (12, .union 30 993),
  (3, .union 31 993),
  (1, .score 0),
  (1, .score 1),
  (16, .score 4),
  (16, .score 5),
  (310, .known 1023),
  (270, .known 1022),
  (286, .known 1021)
]
def tenLeafProof142 : ShapeUnsat 10 tenLeafShape142 [] := .leaf tenLeafCombo142 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
