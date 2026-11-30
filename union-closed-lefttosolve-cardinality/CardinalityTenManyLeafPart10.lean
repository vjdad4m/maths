import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape75 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (3,1)]
private def tenLeafCombo75 : ShapeLPCombo 10 := [
  (24, .unit 0),
  (6, .union 7 35),
  (5, .union 7 37),
  (3, .union 7 56),
  (12, .union 7 58),
  (6, .union 7 518),
  (7, .union 7 962),
  (21, .union 7 964),
  (2, .union 37 962),
  (6, .union 38 962),
  (21, .union 56 961),
  (6, .union 56 962),
  (3, .union 57 62),
  (6, .union 57 515),
  (12, .union 57 960),
  (9, .union 58 960),
  (3, .union 59 60),
  (3, .union 60 517),
  (15, .union 60 960),
  (3, .union 61 517),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (9, .score 5),
  (10, .score 9),
  (244, .known 1023),
  (186, .known 1022),
  (186, .known 1021),
  (186, .known 1019)
]
def tenLeafProof75 : ShapeUnsat 10 tenLeafShape75 [] := .leaf tenLeafCombo75 (by decide +kernel)

def tenLeafShape76 : OmissionShape := [(1,0), (1,0), (1,0), (2,1), (4,0)]
private def tenLeafCombo76 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (5, .union 7 35),
  (7, .union 7 37),
  (16, .union 7 58),
  (1, .union 7 59),
  (4, .union 7 61),
  (1, .union 7 62),
  (14, .union 7 961),
  (12, .union 7 964),
  (1, .union 37 964),
  (1, .union 38 960),
  (4, .union 38 965),
  (20, .union 56 962),
  (10, .union 56 964),
  (12, .union 57 960),
  (9, .union 57 961),
  (2, .union 58 960),
  (21, .union 60 960),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (10, .score 5),
  (10, .score 6),
  (246, .known 1023),
  (190, .known 1022),
  (184, .known 1021),
  (190, .known 1019)
]
def tenLeafProof76 : ShapeUnsat 10 tenLeafShape76 [] := .leaf tenLeafCombo76 (by decide +kernel)

def tenLeafShape77 : OmissionShape := [(1,0), (1,0), (1,0), (2,2), (3,0)]
private def tenLeafCombo77 : ShapeLPCombo 10 := [
  (22, .unit 0),
  (4, .union 7 97),
  (8, .union 7 98),
  (4, .union 7 100),
  (19, .union 7 120),
  (6, .union 7 122),
  (1, .union 7 898),
  (9, .union 7 960),
  (4, .union 35 897),
  (22, .union 35 899),
  (22, .union 37 896),
  (25, .union 38 900),
  (10, .union 39 896),
  (3, .union 39 898),
  (33, .union 67 898),
  (29, .union 69 897),
  (11, .union 70 901),
  (22, .union 70 902),
  (10, .union 71 896),
  (7, .union 71 900),
  (5, .union 71 901),
  (2, .score 0),
  (1, .score 1),
  (2, .score 2),
  (5, .score 5),
  (4, .score 6),
  (7, .score 7),
  (217, .known 1023),
  (159, .known 1022),
  (169, .known 1021),
  (159, .known 1019)
]
def tenLeafProof77 : ShapeUnsat 10 tenLeafShape77 [] := .leaf tenLeafCombo77 (by decide +kernel)

def tenLeafShape79 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (3,1)]
private def tenLeafCombo79 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (22, .union 7 56),
  (1, .union 7 61),
  (6, .union 7 515),
  (1, .union 7 517),
  (3, .union 7 518),
  (6, .union 7 960),
  (22, .union 7 961),
  (1, .union 7 962),
  (9, .union 56 960),
  (1, .union 56 964),
  (21, .union 57 960),
  (21, .union 58 962),
  (3, .union 59 518),
  (21, .union 60 964),
  (2, .union 61 517),
  (3, .union 62 517),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (10, .score 3),
  (10, .score 9),
  (247, .known 1023),
  (188, .known 1022),
  (188, .known 1021),
  (188, .known 1019)
]
def tenLeafProof79 : ShapeUnsat 10 tenLeafShape79 [] := .leaf tenLeafCombo79 (by decide +kernel)

def tenLeafShape80 : OmissionShape := [(1,0), (1,0), (1,0), (3,0), (4,0)]
private def tenLeafCombo80 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (8, .union 7 56),
  (2, .union 7 59),
  (14, .union 7 60),
  (1, .union 7 61),
  (2, .union 7 62),
  (10, .union 7 960),
  (22, .union 7 964),
  (1, .union 56 961),
  (24, .union 56 962),
  (21, .union 57 961),
  (22, .union 58 960),
  (8, .union 60 960),
  (1, .union 961 964),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (10, .score 3),
  (10, .score 6),
  (251, .known 1023),
  (187, .known 1022),
  (189, .known 1021),
  (187, .known 1019)
]
def tenLeafProof80 : ShapeUnsat 10 tenLeafShape80 [] := .leaf tenLeafCombo80 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
