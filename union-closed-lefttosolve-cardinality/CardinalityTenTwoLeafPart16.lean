import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape305 : OmissionShape := [(1,1), (1,1), (6,0)]
private def tenLeafCombo305 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (10, .union 11 1008),
  (10, .union 14 1008),
  (8, .union 15 1008),
  (2, .score 1),
  (16, .score 3),
  (16, .score 4),
  (325, .known 1023),
  (290, .known 1022),
  (290, .known 1019)
]
def tenLeafProof305 : ShapeUnsat 10 tenLeafShape305 [] := .leaf tenLeafCombo305 (by decide +kernel)

def tenLeafShape308 : OmissionShape := [(1,1), (1,2), (2,0), (2,1)]
private def tenLeafCombo308 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (5, .union 11 104),
  (2, .union 11 112),
  (20, .union 11 120),
  (3, .union 19 28),
  (28, .union 19 896),
  (3, .union 26 104),
  (5, .union 28 515),
  (23, .union 28 608),
  (2, .union 28 898),
  (11, .union 28 912),
  (7, .union 28 992),
  (7, .union 98 104),
  (2, .union 98 112),
  (17, .union 98 124),
  (6, .union 99 104),
  (5, .union 99 112),
  (18, .union 99 912),
  (21, .union 104 896),
  (3, .union 104 912),
  (27, .union 112 904),
  (13, .union 112 992),
  (3, .union 120 896),
  (8, .union 124 992),
  (7, .score 1),
  (4, .score 3),
  (3, .score 4),
  (4, .score 5),
  (7, .score 9),
  (254, .known 1023),
  (229, .known 1022),
  (229, .known 1019)
]
def tenLeafProof308 : ShapeUnsat 10 tenLeafShape308 [] := .leaf tenLeafCombo308 (by decide +kernel)

def tenLeafShape309 : OmissionShape := [(1,1), (1,2), (2,0), (3,0)]
private def tenLeafCombo309 : ShapeLPCombo 10 := [
  (26, .unit 0),
  (31, .union 11 912),
  (3, .union 11 992),
  (29, .union 19 896),
  (1, .union 19 904),
  (3, .union 26 904),
  (17, .union 28 98),
  (2, .union 28 896),
  (26, .union 28 899),
  (4, .union 98 904),
  (10, .union 99 896),
  (14, .union 99 904),
  (19, .union 104 896),
  (16, .union 104 898),
  (13, .union 112 904),
  (19, .union 112 992),
  (2, .union 120 896),
  (7, .union 898 904),
  (7, .union 912 992),
  (6, .score 1),
  (4, .score 3),
  (4, .score 4),
  (6, .score 5),
  (6, .score 7),
  (259, .known 1023),
  (233, .known 1022),
  (233, .known 1019)
]
def tenLeafProof309 : ShapeUnsat 10 tenLeafShape309 [] := .leaf tenLeafCombo309 (by decide +kernel)

def tenLeafShape310 : OmissionShape := [(1,1), (1,2), (2,3)]
private def tenLeafCombo310 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (1, .union 11 28),
  (22, .union 11 648),
  (4, .union 19 280),
  (19, .union 19 400),
  (5, .union 28 400),
  (3, .union 28 642),
  (10, .union 28 656),
  (10, .union 28 776),
  (16, .union 28 896),
  (9, .union 131 156),
  (17, .union 131 536),
  (22, .union 152 515),
  (4, .union 156 284),
  (3, .union 156 386),
  (8, .union 156 784),
  (11, .union 259 784),
  (16, .union 259 992),
  (3, .union 280 770),
  (6, .union 280 784),
  (9, .union 280 896),
  (20, .union 284 992),
  (25, .union 392 540),
  (5, .union 515 536),
  (2, .union 648 896),
  (15, .union 656 776),
  (7, .score 1),
  (4, .score 3),
  (4, .score 4),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (245, .known 1023),
  (221, .known 1022),
  (221, .known 1019)
]
def tenLeafProof310 : ShapeUnsat 10 tenLeafShape310 [] := .leaf tenLeafCombo310 (by decide +kernel)

def tenLeafShape311 : OmissionShape := [(1,1), (1,2), (3,2)]
private def tenLeafCombo311 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (30, .union 11 992),
  (24, .union 19 28),
  (6, .union 19 992),
  (11, .union 28 259),
  (4, .union 28 992),
  (17, .union 259 515),
  (1, .union 259 992),
  (13, .union 515 992),
  (7, .score 1),
  (6, .score 3),
  (6, .score 4),
  (6, .score 8),
  (6, .score 9),
  (298, .known 1023),
  (268, .known 1022),
  (268, .known 1019)
]
def tenLeafProof311 : ShapeUnsat 10 tenLeafShape311 [] := .leaf tenLeafCombo311 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
