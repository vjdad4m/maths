import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape159 : OmissionShape := [(1,0), (1,0), (8,0)]
private def tenLeafCombo159 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (33, .score 2),
  (333, .known 1023),
  (300, .known 1022),
  (300, .known 1021)
]
def tenLeafProof159 : ShapeUnsat 10 tenLeafShape159 [] := .leaf tenLeafCombo159 (by decide +kernel)

def tenLeafShape180 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (2,1)]
private def tenLeafCombo180 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (27, .union 7 121),
  (4, .union 7 537),
  (13, .union 7 897),
  (8, .union 7 992),
  (19, .union 25 100),
  (10, .union 25 101),
  (16, .union 25 102),
  (10, .union 25 608),
  (4, .union 25 609),
  (6, .union 28 97),
  (4, .union 28 120),
  (10, .union 28 896),
  (16, .union 29 97),
  (21, .union 30 897),
  (17, .union 31 97),
  (3, .union 97 518),
  (10, .union 97 536),
  (8, .union 97 920),
  (6, .union 101 896),
  (5, .union 102 896),
  (17, .union 103 896),
  (9, .union 120 896),
  (17, .union 120 897),
  (1, .score 0),
  (6, .score 2),
  (5, .score 3),
  (5, .score 5),
  (8, .score 9),
  (250, .known 1023),
  (215, .known 1022),
  (225, .known 1021)
]
def tenLeafProof180 : ShapeUnsat 10 tenLeafShape180 [] := .leaf tenLeafCombo180 (by decide +kernel)

def tenLeafShape181 : OmissionShape := [(1,0), (1,1), (2,0), (2,0), (3,0)]
private def tenLeafCombo181 : ShapeLPCombo 10 := [
  (27, .unit 0),
  (9, .union 7 120),
  (27, .union 7 897),
  (4, .union 7 921),
  (2, .union 25 100),
  (2, .union 25 101),
  (19, .union 25 102),
  (2, .union 25 900),
  (27, .union 25 992),
  (4, .union 25 993),
  (18, .union 28 97),
  (2, .union 29 897),
  (13, .union 30 97),
  (7, .union 30 897),
  (27, .union 97 920),
  (16, .union 100 897),
  (31, .union 120 896),
  (1, .union 120 897),
  (26, .union 121 896),
  (2, .score 0),
  (8, .score 2),
  (5, .score 3),
  (5, .score 5),
  (7, .score 7),
  (266, .known 1023),
  (203, .known 1022),
  (239, .known 1021)
]
def tenLeafProof181 : ShapeUnsat 10 tenLeafShape181 [] := .leaf tenLeafCombo181 (by decide +kernel)

def tenLeafShape182 : OmissionShape := [(1,0), (1,1), (2,0), (2,3)]
private def tenLeafCombo182 : ShapeLPCombo 10 := [
  (24, .unit 0),
  (3, .union 7 25),
  (20, .union 7 152),
  (10, .union 7 536),
  (25, .union 25 134),
  (13, .union 25 262),
  (8, .union 25 641),
  (21, .union 28 896),
  (22, .union 30 537),
  (1, .union 30 897),
  (7, .union 133 385),
  (5, .union 135 281),
  (8, .union 152 385),
  (14, .union 152 792),
  (7, .union 153 517),
  (16, .union 153 769),
  (4, .union 153 792),
  (2, .union 261 408),
  (6, .union 261 537),
  (12, .union 262 536),
  (6, .union 263 664),
  (17, .union 280 518),
  (25, .union 280 992),
  (8, .union 281 536),
  (14, .union 281 641),
  (12, .union 385 536),
  (2, .union 385 992),
  (5, .union 408 664),
  (12, .union 408 769),
  (8, .union 518 664),
  (6, .union 519 641),
  (1, .union 536 896),
  (3, .score 0),
  (7, .score 2),
  (4, .score 3),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (243, .known 1023),
  (170, .known 1022),
  (218, .known 1021)
]
def tenLeafProof182 : ShapeUnsat 10 tenLeafShape182 [] := .leaf tenLeafCombo182 (by decide +kernel)

def tenLeafShape183 : OmissionShape := [(1,0), (1,1), (2,0), (3,2)]
private def tenLeafCombo183 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (5, .union 7 281),
  (27, .union 7 536),
  (5, .union 7 537),
  (6, .union 7 769),
  (8, .union 7 992),
  (3, .union 25 261),
  (23, .union 25 262),
  (2, .union 25 517),
  (26, .union 25 992),
  (23, .union 28 280),
  (1, .union 28 769),
  (2, .union 30 280),
  (23, .union 30 518),
  (2, .union 280 517),
  (3, .score 0),
  (7, .score 2),
  (7, .score 3),
  (7, .score 8),
  (7, .score 9),
  (300, .known 1023),
  (216, .known 1022),
  (270, .known 1021)
]
def tenLeafProof183 : ShapeUnsat 10 tenLeafShape183 [] := .leaf tenLeafCombo183 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
