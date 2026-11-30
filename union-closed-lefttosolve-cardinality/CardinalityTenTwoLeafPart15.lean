import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape300 : OmissionShape := [(1,1), (1,1), (2,4)]
private def tenLeafCombo300 : ShapeLPCombo 10 := [
  (22, .unit 0),
  (9, .union 11 268),
  (8, .union 11 392),
  (8, .union 14 76),
  (9, .union 14 704),
  (14, .union 15 67),
  (4, .union 15 642),
  (5, .union 67 328),
  (9, .union 67 386),
  (12, .union 76 648),
  (10, .union 76 832),
  (3, .union 76 960),
  (5, .union 131 396),
  (27, .union 131 524),
  (4, .union 140 387),
  (25, .union 140 515),
  (2, .union 140 578),
  (3, .union 140 642),
  (4, .union 140 771),
  (11, .union 194 268),
  (11, .union 195 387),
  (5, .union 200 259),
  (4, .union 200 323),
  (7, .union 200 643),
  (9, .union 204 322),
  (9, .union 204 832),
  (10, .union 259 392),
  (8, .union 259 396),
  (7, .union 259 588),
  (1, .union 268 448),
  (15, .union 268 896),
  (4, .union 323 776),
  (10, .union 328 896),
  (15, .union 332 704),
  (5, .union 386 776),
  (2, .union 392 776),
  (8, .union 396 584),
  (14, .union 448 652),
  (3, .union 448 770),
  (11, .union 448 780),
  (3, .union 524 832),
  (1, .union 648 960),
  (2, .union 770 896),
  (5, .score 1),
  (5, .score 3),
  (3, .score 6),
  (2, .score 7),
  (3, .score 8),
  (4, .score 9),
  (220, .known 1023),
  (198, .known 1022),
  (198, .known 1019)
]
def tenLeafProof300 : ShapeUnsat 10 tenLeafShape300 [] := .leaf tenLeafCombo300 (by decide +kernel)

def tenLeafShape301 : OmissionShape := [(1,1), (1,1), (3,0), (3,0)]
private def tenLeafCombo301 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (12, .union 11 112),
  (12, .union 14 112),
  (11, .union 15 112),
  (17, .union 112 904),
  (17, .union 112 908),
  (7, .union 114 896),
  (5, .union 114 1008),
  (11, .union 115 1008),
  (26, .union 120 896),
  (28, .union 124 896),
  (3, .union 898 1008),
  (8, .score 1),
  (6, .score 3),
  (6, .score 4),
  (7, .score 7),
  (284, .known 1023),
  (255, .known 1022),
  (255, .known 1019)
]
def tenLeafProof301 : ShapeUnsat 10 tenLeafShape301 [] := .leaf tenLeafCombo301 (by decide +kernel)

def tenLeafShape302 : OmissionShape := [(1,1), (1,1), (3,3)]
private def tenLeafCombo302 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (4, .union 131 259),
  (4, .union 131 515),
  (21, .union 131 1008),
  (25, .union 140 515),
  (4, .union 140 524),
  (15, .union 259 524),
  (10, .union 259 896),
  (8, .union 268 896),
  (21, .union 268 1008),
  (10, .union 524 896),
  (8, .score 1),
  (8, .score 3),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (292, .known 1023),
  (263, .known 1022),
  (263, .known 1019)
]
def tenLeafProof302 : ShapeUnsat 10 tenLeafShape302 [] := .leaf tenLeafCombo302 (by decide +kernel)

def tenLeafShape303 : OmissionShape := [(1,1), (1,1), (4,2)]
private def tenLeafCombo303 : ShapeLPCombo 10 := [
  (32, .unit 0),
  (32, .union 259 1008),
  (9, .union 268 515),
  (14, .union 515 1008),
  (7, .score 1),
  (11, .score 3),
  (6, .score 8),
  (7, .score 9),
  (315, .known 1023),
  (284, .known 1022),
  (284, .known 1019)
]
def tenLeafProof303 : ShapeUnsat 10 tenLeafShape303 [] := .leaf tenLeafCombo303 (by decide +kernel)

def tenLeafShape304 : OmissionShape := [(1,1), (1,1), (5,1)]
private def tenLeafCombo304 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (10, .union 11 1008),
  (10, .union 14 1008),
  (8, .union 15 1008),
  (9, .score 1),
  (9, .score 3),
  (5, .score 4),
  (10, .score 9),
  (325, .known 1023),
  (290, .known 1022),
  (290, .known 1019)
]
def tenLeafProof304 : ShapeUnsat 10 tenLeafShape304 [] := .leaf tenLeafCombo304 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
