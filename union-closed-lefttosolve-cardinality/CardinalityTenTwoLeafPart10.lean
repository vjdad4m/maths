import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape205 : OmissionShape := [(1,0), (1,2), (2,0), (3,1)]
private def tenLeafCombo205 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (21, .union 13 49),
  (26, .union 14 49),
  (2, .union 15 49),
  (21, .union 15 961),
  (2, .union 49 560),
  (13, .union 49 961),
  (9, .union 52 56),
  (4, .union 52 560),
  (14, .union 52 960),
  (1, .union 53 57),
  (24, .union 53 960),
  (18, .union 56 960),
  (24, .union 57 961),
  (1, .score 0),
  (6, .score 2),
  (6, .score 3),
  (6, .score 4),
  (9, .score 9),
  (277, .known 1023),
  (236, .known 1022),
  (250, .known 1021)
]
def tenLeafProof205 : ShapeUnsat 10 tenLeafShape205 [] := .leaf tenLeafCombo205 (by decide +kernel)

def tenLeafShape206 : OmissionShape := [(1,0), (1,2), (2,0), (4,0)]
private def tenLeafCombo206 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (10, .union 13 49),
  (11, .union 13 960),
  (24, .union 14 49),
  (23, .union 15 49),
  (8, .union 49 960),
  (26, .union 52 960),
  (13, .union 53 960),
  (13, .union 53 961),
  (26, .union 56 961),
  (25, .union 57 961),
  (6, .score 2),
  (6, .score 3),
  (6, .score 4),
  (9, .score 6),
  (276, .known 1023),
  (241, .known 1022),
  (249, .known 1021)
]
def tenLeafProof206 : ShapeUnsat 10 tenLeafShape206 [] := .leaf tenLeafCombo206 (by decide +kernel)

def tenLeafShape207 : OmissionShape := [(1,0), (1,2), (2,1), (2,1)]
private def tenLeafCombo207 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (6, .union 13 113),
  (18, .union 13 896),
  (18, .union 14 112),
  (15, .union 14 116),
  (9, .union 14 897),
  (28, .union 15 112),
  (5, .union 69 896),
  (5, .union 73 517),
  (6, .union 112 896),
  (5, .union 112 900),
  (28, .union 113 896),
  (13, .union 113 897),
  (5, .union 116 521),
  (5, .union 116 904),
  (25, .union 120 897),
  (20, .union 900 904),
  (3, .score 0),
  (5, .score 2),
  (5, .score 3),
  (8, .score 6),
  (8, .score 9),
  (279, .known 1023),
  (203, .known 1022),
  (251, .known 1021)
]
def tenLeafProof207 : ShapeUnsat 10 tenLeafShape207 [] := .leaf tenLeafCombo207 (by decide +kernel)

def tenLeafShape208 : OmissionShape := [(1,0), (1,2), (2,1), (3,0)]
private def tenLeafCombo208 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (2, .union 13 113),
  (23, .union 13 896),
  (4, .union 14 113),
  (17, .union 14 116),
  (17, .union 14 120),
  (5, .union 14 897),
  (28, .union 15 896),
  (5, .union 69 73),
  (6, .union 112 896),
  (25, .union 112 900),
  (25, .union 112 904),
  (42, .union 113 897),
  (9, .union 116 120),
  (3, .score 0),
  (5, .score 2),
  (5, .score 3),
  (8, .score 6),
  (8, .score 7),
  (280, .known 1023),
  (204, .known 1022),
  (252, .known 1021)
]
def tenLeafProof208 : ShapeUnsat 10 tenLeafShape208 [] := .leaf tenLeafCombo208 (by decide +kernel)

def tenLeafShape209 : OmissionShape := [(1,0), (1,2), (2,4)]
private def tenLeafCombo209 : ShapeLPCombo 10 := [
  (21, .unit 0),
  (7, .union 13 524),
  (9, .union 13 577),
  (6, .union 14 193),
  (9, .union 14 521),
  (17, .union 14 580),
  (3, .union 15 521),
  (15, .union 15 641),
  (8, .union 69 772),
  (13, .union 69 896),
  (5, .union 73 392),
  (17, .union 73 448),
  (6, .union 76 641),
  (6, .union 76 897),
  (13, .union 78 137),
  (22, .union 133 832),
  (7, .union 137 448),
  (1, .union 137 524),
  (2, .union 140 321),
  (10, .union 140 392),
  (3, .union 142 521),
  (1, .union 142 704),
  (10, .union 142 772),
  (3, .union 193 328),
  (18, .union 193 776),
  (10, .union 196 526),
  (8, .union 196 769),
  (18, .union 200 769),
  (15, .union 261 328),
  (7, .union 261 641),
  (11, .union 265 270),
  (7, .union 265 705),
  (3, .union 265 960),
  (11, .union 268 644),
  (1, .union 268 705),
  (2, .union 270 769),
  (7, .union 321 644),
  (18, .union 321 648),
  (8, .union 324 833),
  (11, .union 324 896),
  (4, .union 385 524),
  (24, .union 385 704),
  (18, .union 388 577),
  (1, .union 392 449),
  (3, .union 392 526),
  (7, .union 449 521),
  (1, .union 517 521),
  (18, .union 517 584),
  (2, .union 517 832),
  (1, .union 580 897),
  (2, .score 0),
  (4, .score 2),
  (4, .score 3),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (205, .known 1023),
  (142, .known 1022),
  (185, .known 1021)
]
def tenLeafProof209 : ShapeUnsat 10 tenLeafShape209 [] := .leaf tenLeafCombo209 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
