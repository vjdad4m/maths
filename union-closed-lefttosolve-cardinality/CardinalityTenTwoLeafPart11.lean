import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape210 : OmissionShape := [(1,0), (1,2), (3,0), (3,0)]
private def tenLeafCombo210 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (22, .union 13 904),
  (34, .union 14 112),
  (4, .union 14 896),
  (2, .union 14 897),
  (5, .union 15 113),
  (4, .union 15 116),
  (15, .union 15 896),
  (26, .union 112 900),
  (41, .union 113 896),
  (4, .union 113 904),
  (22, .union 116 897),
  (26, .union 120 897),
  (3, .score 0),
  (5, .score 2),
  (5, .score 3),
  (8, .score 4),
  (8, .score 7),
  (282, .known 1023),
  (205, .known 1022),
  (254, .known 1021)
]
def tenLeafProof210 : ShapeUnsat 10 tenLeafShape210 [] := .leaf tenLeafCombo210 (by decide +kernel)

def tenLeafShape211 : OmissionShape := [(1,0), (1,2), (3,3)]
private def tenLeafCombo211 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (14, .union 13 261),
  (8, .union 13 769),
  (9, .union 14 641),
  (21, .union 14 769),
  (7, .union 14 896),
  (4, .union 15 133),
  (21, .union 15 385),
  (20, .union 133 641),
  (4, .union 137 265),
  (2, .union 137 388),
  (5, .union 137 392),
  (1, .union 137 517),
  (16, .union 137 521),
  (5, .union 261 648),
  (5, .union 261 776),
  (23, .union 265 517),
  (8, .union 385 521),
  (2, .union 521 644),
  (2, .union 521 772),
  (2, .score 0),
  (6, .score 2),
  (5, .score 3),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (288, .known 1023),
  (221, .known 1022),
  (259, .known 1021)
]
def tenLeafProof211 : ShapeUnsat 10 tenLeafShape211 [] := .leaf tenLeafCombo211 (by decide +kernel)

def tenLeafShape212 : OmissionShape := [(1,0), (1,2), (4,2)]
private def tenLeafCombo212 : ShapeLPCombo 10 := [
  (37, .unit 0),
  (4, .union 13 1008),
  (41, .union 14 1008),
  (5, .score 0),
  (8, .score 2),
  (8, .score 3),
  (8, .score 8),
  (8, .score 9),
  (366, .known 1023),
  (190, .known 1022),
  (326, .known 1021)
]
def tenLeafProof212 : ShapeUnsat 10 tenLeafShape212 [] := .leaf tenLeafCombo212 (by decide +kernel)

def tenLeafShape213 : OmissionShape := [(1,0), (1,2), (5,1)]
private def tenLeafCombo213 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (7, .union 13 1008),
  (26, .union 14 1008),
  (4, .union 15 1008),
  (3, .score 0),
  (8, .score 2),
  (8, .score 3),
  (7, .score 4),
  (9, .score 9),
  (346, .known 1023),
  (239, .known 1022),
  (308, .known 1021)
]
def tenLeafProof213 : ShapeUnsat 10 tenLeafShape213 [] := .leaf tenLeafCombo213 (by decide +kernel)

def tenLeafShape214 : OmissionShape := [(1,0), (1,2), (6,0)]
private def tenLeafCombo214 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (7, .union 13 1008),
  (26, .union 14 1008),
  (4, .union 15 1008),
  (3, .score 0),
  (3, .score 2),
  (14, .score 3),
  (16, .score 4),
  (346, .known 1023),
  (239, .known 1022),
  (308, .known 1021)
]
def tenLeafProof214 : ShapeUnsat 10 tenLeafShape214 [] := .leaf tenLeafCombo214 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
