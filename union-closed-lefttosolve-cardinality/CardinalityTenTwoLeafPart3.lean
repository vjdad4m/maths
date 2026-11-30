import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape143 : OmissionShape := [(1,0), (1,0), (2,2), (2,2)]
private def tenLeafCombo143 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (6, .union 19 61),
  (23, .union 19 769),
  (17, .union 19 961),
  (5, .union 35 273),
  (23, .union 35 529),
  (5, .union 35 770),
  (8, .union 35 960),
  (5, .union 35 961),
  (8, .union 49 515),
  (15, .union 49 545),
  (5, .union 50 530),
  (25, .union 60 259),
  (3, .union 60 545),
  (21, .union 61 259),
  (4, .union 273 515),
  (13, .union 273 960),
  (5, .union 274 515),
  (23, .union 289 515),
  (5, .union 290 545),
  (6, .union 515 960),
  (5, .union 546 961),
  (3, .score 1),
  (6, .score 4),
  (6, .score 5),
  (6, .score 8),
  (6, .score 9),
  (276, .known 1023),
  (243, .known 1022),
  (195, .known 1021)
]
def tenLeafProof143 : ShapeUnsat 10 tenLeafShape143 [] := .leaf tenLeafCombo143 (by decide +kernel)

def tenLeafShape144 : OmissionShape := [(1,0), (1,0), (2,2), (3,1)]
private def tenLeafCombo144 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (24, .union 19 960),
  (3, .union 19 961),
  (22, .union 35 961),
  (33, .union 35 962),
  (6, .union 49 961),
  (7, .union 50 960),
  (6, .union 60 515),
  (22, .union 60 960),
  (2, .union 62 515),
  (3, .score 0),
  (3, .score 1),
  (10, .score 4),
  (6, .score 5),
  (12, .score 9),
  (326, .known 1023),
  (241, .known 1022),
  (244, .known 1021)
]
def tenLeafProof144 : ShapeUnsat 10 tenLeafShape144 [] := .leaf tenLeafCombo144 (by decide +kernel)

def tenLeafShape145 : OmissionShape := [(1,0), (1,0), (2,2), (4,0)]
private def tenLeafCombo145 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (20, .union 19 960),
  (33, .union 19 962),
  (27, .union 35 961),
  (6, .union 49 960),
  (6, .union 50 961),
  (28, .union 60 960),
  (3, .score 0),
  (3, .score 1),
  (6, .score 4),
  (9, .score 5),
  (12, .score 6),
  (328, .known 1023),
  (243, .known 1022),
  (243, .known 1021)
]
def tenLeafProof145 : ShapeUnsat 10 tenLeafShape145 [] := .leaf tenLeafCombo145 (by decide +kernel)

def tenLeafShape146 : OmissionShape := [(1,0), (1,0), (2,3), (3,0)]
private def tenLeafCombo146 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (3, .union 19 97),
  (3, .union 19 98),
  (35, .union 19 897),
  (19, .union 35 81),
  (5, .union 35 898),
  (16, .union 35 928),
  (23, .union 49 898),
  (23, .union 50 896),
  (3, .union 51 899),
  (23, .union 67 896),
  (13, .union 67 897),
  (5, .union 67 912),
  (4, .union 81 896),
  (9, .union 82 896),
  (14, .union 82 960),
  (3, .union 83 99),
  (20, .union 97 898),
  (20, .union 98 899),
  (5, .union 112 899),
  (9, .union 912 928),
  (11, .union 912 960),
  (3, .score 0),
  (3, .score 1),
  (5, .score 4),
  (5, .score 5),
  (5, .score 6),
  (8, .score 7),
  (277, .known 1023),
  (202, .known 1022),
  (202, .known 1021)
]
def tenLeafProof146 : ShapeUnsat 10 tenLeafShape146 [] := .leaf tenLeafCombo146 (by decide +kernel)

def tenLeafShape148 : OmissionShape := [(1,0), (1,0), (3,0), (3,2)]
private def tenLeafCombo148 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (26, .union 28 259),
  (18, .union 28 992),
  (11, .union 29 259),
  (17, .union 29 515),
  (13, .union 30 515),
  (8, .union 30 769),
  (8, .union 30 770),
  (15, .union 259 992),
  (3, .score 0),
  (3, .score 1),
  (12, .score 2),
  (6, .score 8),
  (9, .score 9),
  (330, .known 1023),
  (244, .known 1022),
  (244, .known 1021)
]
def tenLeafProof148 : ShapeUnsat 10 tenLeafShape148 [] := .leaf tenLeafCombo148 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
