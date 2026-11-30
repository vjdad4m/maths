import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape184 : OmissionShape := [(1,0), (1,1), (2,0), (4,1)]
private def tenLeafCombo184 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (14, .union 7 25),
  (43, .union 7 992),
  (3, .union 25 28),
  (2, .union 25 992),
  (37, .union 25 993),
  (1, .score 0),
  (9, .score 2),
  (9, .score 3),
  (4, .score 5),
  (9, .score 9),
  (306, .known 1023),
  (258, .known 1022),
  (276, .known 1021)
]
def tenLeafProof184 : ShapeUnsat 10 tenLeafShape184 [] := .leaf tenLeafCombo184 (by decide +kernel)

def tenLeafShape185 : OmissionShape := [(1,0), (1,1), (2,0), (5,0)]
private def tenLeafCombo185 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (14, .union 7 25),
  (44, .union 7 992),
  (15, .union 7 993),
  (3, .union 25 28),
  (22, .union 25 993),
  (1, .score 0),
  (6, .score 2),
  (11, .score 3),
  (13, .score 5),
  (306, .known 1023),
  (258, .known 1022),
  (276, .known 1021)
]
def tenLeafProof185 : ShapeUnsat 10 tenLeafShape185 [] := .leaf tenLeafCombo185 (by decide +kernel)

def tenLeafShape186 : OmissionShape := [(1,0), (1,1), (2,1), (2,2)]
private def tenLeafCombo186 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (36, .union 7 960),
  (3, .union 38 261),
  (4, .union 56 262),
  (26, .union 56 769),
  (29, .union 56 961),
  (29, .union 57 518),
  (8, .union 57 960),
  (26, .union 262 568),
  (3, .union 312 517),
  (4, .union 312 568),
  (19, .union 312 960),
  (4, .union 312 961),
  (4, .score 0),
  (8, .score 2),
  (8, .score 5),
  (5, .score 8),
  (5, .score 9),
  (293, .known 1023),
  (193, .known 1022),
  (264, .known 1021)
]
def tenLeafProof186 : ShapeUnsat 10 tenLeafShape186 [] := .leaf tenLeafCombo186 (by decide +kernel)

def tenLeafShape187 : OmissionShape := [(1,0), (1,1), (2,1), (3,1)]
private def tenLeafCombo187 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (3, .union 7 38),
  (6, .union 7 56),
  (23, .union 7 57),
  (3, .union 7 518),
  (38, .union 7 960),
  (34, .union 56 961),
  (8, .union 57 960),
  (2, .score 0),
  (5, .score 2),
  (12, .score 5),
  (12, .score 9),
  (306, .known 1023),
  (242, .known 1022),
  (275, .known 1021)
]
def tenLeafProof187 : ShapeUnsat 10 tenLeafShape187 [] := .leaf tenLeafCombo187 (by decide +kernel)

def tenLeafShape188 : OmissionShape := [(1,0), (1,1), (2,1), (4,0)]
private def tenLeafCombo188 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (6, .union 7 38),
  (31, .union 7 56),
  (38, .union 7 960),
  (10, .union 56 961),
  (7, .union 57 960),
  (21, .union 57 961),
  (3, .union 60 960),
  (2, .score 0),
  (5, .score 2),
  (12, .score 5),
  (12, .score 6),
  (309, .known 1023),
  (237, .known 1022),
  (278, .known 1021)
]
def tenLeafProof188 : ShapeUnsat 10 tenLeafShape188 [] := .leaf tenLeafCombo188 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
