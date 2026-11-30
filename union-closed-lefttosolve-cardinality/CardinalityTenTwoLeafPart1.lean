import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape132 : OmissionShape := [(1,0), (1,0), (2,0), (2,1), (3,0)]
private def tenLeafCombo132 : ShapeLPCombo 10 := [
  (27, .unit 0),
  (21, .union 13 113),
  (21, .union 13 896),
  (20, .union 13 898),
  (5, .union 14 76),
  (17, .union 14 112),
  (24, .union 14 897),
  (17, .union 14 898),
  (22, .union 15 67),
  (3, .union 15 112),
  (14, .union 15 113),
  (27, .union 15 115),
  (19, .union 112 896),
  (10, .union 114 897),
  (27, .union 114 899),
  (1, .score 0),
  (1, .score 1),
  (5, .score 2),
  (10, .score 6),
  (10, .score 7),
  (267, .known 1023),
  (213, .known 1022),
  (219, .known 1021)
]
def tenLeafProof132 : ShapeUnsat 10 tenLeafShape132 [] := .leaf tenLeafCombo132 (by decide +kernel)

def tenLeafShape134 : OmissionShape := [(1,0), (1,0), (2,0), (3,0), (3,0)]
private def tenLeafCombo134 : ShapeLPCombo 10 := [
  (27, .unit 0),
  (17, .union 13 112),
  (3, .union 13 114),
  (27, .union 13 115),
  (17, .union 13 897),
  (26, .union 14 112),
  (6, .union 14 113),
  (26, .union 14 898),
  (13, .union 15 114),
  (43, .union 15 896),
  (6, .union 15 897),
  (8, .union 113 898),
  (27, .union 113 899),
  (19, .union 114 897),
  (1, .score 0),
  (2, .score 1),
  (5, .score 2),
  (9, .score 4),
  (9, .score 7),
  (273, .known 1023),
  (225, .known 1022),
  (211, .known 1021)
]
def tenLeafProof134 : ShapeUnsat 10 tenLeafShape134 [] := .leaf tenLeafCombo134 (by decide +kernel)

def tenLeafShape135 : OmissionShape := [(1,0), (1,0), (2,0), (3,3)]
private def tenLeafCombo135 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (15, .union 13 259),
  (23, .union 13 642),
  (26, .union 14 385),
  (12, .union 14 769),
  (15, .union 15 515),
  (26, .union 131 268),
  (12, .union 131 896),
  (19, .union 140 259),
  (7, .union 140 641),
  (4, .union 259 641),
  (2, .union 386 515),
  (9, .union 386 524),
  (15, .union 386 770),
  (17, .union 515 524),
  (3, .union 515 896),
  (15, .union 641 769),
  (3, .union 642 1008),
  (12, .union 770 1008),
  (3, .score 0),
  (3, .score 1),
  (8, .score 2),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (297, .known 1023),
  (204, .known 1022),
  (204, .known 1021)
]
def tenLeafProof135 : ShapeUnsat 10 tenLeafShape135 [] := .leaf tenLeafCombo135 (by decide +kernel)

def tenLeafShape136 : OmissionShape := [(1,0), (1,0), (2,0), (4,2)]
private def tenLeafCombo136 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (26, .union 13 259),
  (9, .union 13 515),
  (26, .union 14 515),
  (9, .union 14 1008),
  (10, .union 15 1008),
  (9, .union 259 1008),
  (3, .score 0),
  (3, .score 1),
  (12, .score 2),
  (8, .score 8),
  (8, .score 9),
  (342, .known 1023),
  (244, .known 1022),
  (253, .known 1021)
]
def tenLeafProof136 : ShapeUnsat 10 tenLeafShape136 [] := .leaf tenLeafCombo136 (by decide +kernel)

def tenLeafShape137 : OmissionShape := [(1,0), (1,0), (2,0), (5,1)]
private def tenLeafCombo137 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (2, .union 13 1008),
  (17, .union 13 1010),
  (26, .union 14 1008),
  (6, .union 15 1008),
  (2, .score 0),
  (1, .score 1),
  (15, .score 2),
  (17, .score 9),
  (335, .known 1023),
  (249, .known 1022),
  (294, .known 1021)
]
def tenLeafProof137 : ShapeUnsat 10 tenLeafShape137 [] := .leaf tenLeafCombo137 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
