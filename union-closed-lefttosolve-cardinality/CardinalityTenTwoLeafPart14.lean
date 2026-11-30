import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape295 : OmissionShape := [(1,1), (1,1), (2,0), (2,2)]
private def tenLeafCombo295 : ShapeLPCombo 10 := [
  (26, .unit 0),
  (19, .union 11 268),
  (1, .union 11 560),
  (1, .union 11 960),
  (20, .union 14 304),
  (22, .union 15 51),
  (11, .union 50 515),
  (13, .union 50 960),
  (4, .union 51 259),
  (23, .union 56 960),
  (26, .union 60 259),
  (2, .union 259 304),
  (4, .union 259 816),
  (14, .union 268 304),
  (3, .union 268 515),
  (3, .union 304 524),
  (11, .union 515 560),
  (6, .union 515 960),
  (22, .union 524 560),
  (6, .union 524 960),
  (3, .union 770 960),
  (3, .union 776 960),
  (6, .score 1),
  (6, .score 3),
  (6, .score 4),
  (4, .score 8),
  (5, .score 9),
  (262, .known 1023),
  (236, .known 1022),
  (236, .known 1019)
]
def tenLeafProof295 : ShapeUnsat 10 tenLeafShape295 [] := .leaf tenLeafCombo295 (by decide +kernel)

def tenLeafShape296 : OmissionShape := [(1,1), (1,1), (2,0), (3,1)]
private def tenLeafCombo296 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (17, .union 11 51),
  (5, .union 11 515),
  (22, .union 14 960),
  (9, .union 15 51),
  (1, .union 15 56),
  (14, .union 15 960),
  (17, .union 50 56),
  (7, .union 50 560),
  (5, .union 56 524),
  (27, .union 60 960),
  (7, .score 1),
  (7, .score 3),
  (7, .score 4),
  (9, .score 9),
  (292, .known 1023),
  (262, .known 1022),
  (262, .known 1019)
]
def tenLeafProof296 : ShapeUnsat 10 tenLeafShape296 [] := .leaf tenLeafCombo296 (by decide +kernel)

def tenLeafShape297 : OmissionShape := [(1,1), (1,1), (2,0), (4,0)]
private def tenLeafCombo297 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (4, .union 11 960),
  (4, .union 14 960),
  (1, .union 15 960),
  (24, .union 50 960),
  (27, .union 51 960),
  (24, .union 56 1008),
  (16, .union 60 960),
  (11, .union 60 1008),
  (8, .score 1),
  (8, .score 3),
  (5, .score 4),
  (8, .score 6),
  (296, .known 1023),
  (267, .known 1022),
  (267, .known 1019)
]
def tenLeafProof297 : ShapeUnsat 10 tenLeafShape297 [] := .leaf tenLeafCombo297 (by decide +kernel)

def tenLeafShape298 : OmissionShape := [(1,1), (1,1), (2,1), (2,1)]
private def tenLeafCombo298 : ShapeLPCombo 10 := [
  (27, .unit 0),
  (4, .union 11 112),
  (20, .union 11 124),
  (24, .union 14 896),
  (25, .union 15 120),
  (2, .union 15 896),
  (10, .union 67 76),
  (2, .union 67 908),
  (12, .union 76 115),
  (5, .union 112 515),
  (15, .union 112 524),
  (6, .union 112 896),
  (2, .union 112 898),
  (15, .union 112 904),
  (13, .union 112 908),
  (12, .union 114 896),
  (7, .union 124 896),
  (7, .score 1),
  (5, .score 3),
  (7, .score 6),
  (8, .score 9),
  (274, .known 1023),
  (247, .known 1022),
  (247, .known 1019)
]
def tenLeafProof298 : ShapeUnsat 10 tenLeafShape298 [] := .leaf tenLeafCombo298 (by decide +kernel)

def tenLeafShape299 : OmissionShape := [(1,1), (1,1), (2,1), (3,0)]
private def tenLeafCombo299 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (22, .union 11 896),
  (14, .union 14 112),
  (8, .union 14 896),
  (24, .union 15 896),
  (5, .union 67 896),
  (5, .union 76 896),
  (16, .union 112 899),
  (20, .union 112 908),
  (3, .union 114 896),
  (3, .union 120 896),
  (18, .union 898 904),
  (8, .union 898 908),
  (8, .union 899 904),
  (4, .union 899 960),
  (6, .score 1),
  (6, .score 3),
  (9, .score 6),
  (6, .score 7),
  (281, .known 1023),
  (253, .known 1022),
  (253, .known 1019)
]
def tenLeafProof299 : ShapeUnsat 10 tenLeafShape299 [] := .leaf tenLeafCombo299 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
