import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape81 : OmissionShape := [(1,0), (1,0), (1,0), (3,4)]
private def tenLeafCombo81 : ShapeLPCombo 10 := [
  (21, .unit 0),
  (22, .union 7 322),
  (2, .union 7 704),
  (7, .union 67 644),
  (16, .union 67 832),
  (18, .union 69 642),
  (2, .union 69 832),
  (20, .union 70 385),
  (2, .union 70 578),
  (6, .union 131 577),
  (18, .union 131 772),
  (20, .union 133 770),
  (2, .union 134 580),
  (20, .union 134 769),
  (10, .union 193 517),
  (10, .union 193 518),
  (10, .union 194 259),
  (2, .union 194 386),
  (9, .union 194 518),
  (5, .union 196 515),
  (5, .union 196 580),
  (8, .union 196 896),
  (13, .union 259 577),
  (11, .union 261 580),
  (9, .union 261 644),
  (2, .union 262 578),
  (20, .union 262 641),
  (1, .union 321 386),
  (11, .union 321 388),
  (6, .union 321 578),
  (18, .union 324 515),
  (2, .union 386 642),
  (17, .union 386 704),
  (7, .union 388 448),
  (11, .union 448 578),
  (10, .union 517 896),
  (2, .union 518 770),
  (1, .union 577 772),
  (2, .union 642 644),
  (3, .score 0),
  (3, .score 1),
  (3, .score 2),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (205, .known 1023),
  (131, .known 1022),
  (137, .known 1021),
  (127, .known 1019)
]
def tenLeafProof81 : ShapeUnsat 10 tenLeafShape81 [] := .leaf tenLeafCombo81 (by decide +kernel)

def tenLeafShape82 : OmissionShape := [(1,0), (1,0), (1,0), (4,3)]
private def tenLeafCombo82 : ShapeLPCombo 10 := [
  (27, .unit 0),
  (1, .union 7 134),
  (6, .union 7 262),
  (6, .union 7 385),
  (11, .union 7 641),
  (5, .union 7 642),
  (5, .union 7 644),
  (7, .union 7 769),
  (1, .union 7 770),
  (1, .union 7 772),
  (5, .union 131 261),
  (18, .union 131 517),
  (3, .union 131 518),
  (11, .union 133 259),
  (15, .union 133 515),
  (10, .union 134 262),
  (9, .union 134 517),
  (11, .union 259 515),
  (17, .union 261 518),
  (2, .score 0),
  (3, .score 1),
  (3, .score 2),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (265, .known 1023),
  (192, .known 1022),
  (175, .known 1021),
  (175, .known 1019)
]
def tenLeafProof82 : ShapeUnsat 10 tenLeafShape82 [] := .leaf tenLeafCombo82 (by decide +kernel)

def tenLeafShape83 : OmissionShape := [(1,0), (1,0), (1,0), (5,2)]
private def tenLeafCombo83 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (17, .union 7 1016),
  (6, .score 0),
  (6, .score 1),
  (6, .score 2),
  (1, .score 3),
  (8, .score 8),
  (8, .score 9),
  (322, .known 1023),
  (198, .known 1022),
  (198, .known 1021),
  (198, .known 1019)
]
def tenLeafProof83 : ShapeUnsat 10 tenLeafShape83 [] := .leaf tenLeafCombo83 (by decide +kernel)

def tenLeafShape84 : OmissionShape := [(1,0), (1,0), (1,0), (6,1)]
private def tenLeafCombo84 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (17, .union 7 1016),
  (6, .score 0),
  (6, .score 1),
  (6, .score 2),
  (9, .score 3),
  (8, .score 9),
  (322, .known 1023),
  (198, .known 1022),
  (198, .known 1021),
  (198, .known 1019)
]
def tenLeafProof84 : ShapeUnsat 10 tenLeafShape84 [] := .leaf tenLeafCombo84 (by decide +kernel)

def tenLeafShape85 : OmissionShape := [(1,0), (1,0), (1,0), (7,0)]
private def tenLeafCombo85 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (17, .union 7 1016),
  (1, .score 0),
  (1, .score 1),
  (15, .score 2),
  (17, .score 3),
  (322, .known 1023),
  (286, .known 1022),
  (286, .known 1021),
  (21, .known 1019)
]
def tenLeafProof85 : ShapeUnsat 10 tenLeafShape85 [] := .leaf tenLeafCombo85 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
