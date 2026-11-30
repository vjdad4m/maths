import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape312 : OmissionShape := [(1,1), (1,2), (4,1)]
private def tenLeafCombo312 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (24, .union 11 992),
  (2, .union 19 28),
  (22, .union 19 992),
  (29, .union 28 992),
  (8, .score 1),
  (7, .score 3),
  (7, .score 4),
  (10, .score 9),
  (308, .known 1023),
  (277, .known 1022),
  (277, .known 1019)
]
def tenLeafProof312 : ShapeUnsat 10 tenLeafShape312 [] := .leaf tenLeafCombo312 (by decide +kernel)

def tenLeafShape313 : OmissionShape := [(1,1), (1,2), (5,0)]
private def tenLeafCombo313 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (29, .union 11 992),
  (24, .union 19 992),
  (24, .union 28 992),
  (7, .score 1),
  (7, .score 3),
  (7, .score 4),
  (10, .score 5),
  (308, .known 1023),
  (277, .known 1022),
  (277, .known 1019)
]
def tenLeafProof313 : ShapeUnsat 10 tenLeafShape313 [] := .leaf tenLeafCombo313 (by decide +kernel)

def tenLeafShape315 : OmissionShape := [(1,1), (1,3), (2,0), (2,0)]
private def tenLeafCombo315 : ShapeLPCombo 10 := [
  (21, .unit 0),
  (13, .union 11 800),
  (13, .union 11 968),
  (17, .union 19 200),
  (6, .union 19 240),
  (2, .union 19 784),
  (4, .union 26 992),
  (2, .union 27 800),
  (7, .union 35 208),
  (19, .union 35 776),
  (2, .union 42 232),
  (2, .union 42 784),
  (2, .union 43 224),
  (4, .union 50 784),
  (2, .union 51 800),
  (3, .union 56 200),
  (18, .union 56 960),
  (24, .union 60 960),
  (24, .union 194 784),
  (12, .union 195 232),
  (2, .union 195 800),
  (8, .union 195 816),
  (5, .union 195 960),
  (17, .union 200 808),
  (3, .union 200 816),
  (7, .union 208 232),
  (9, .union 208 776),
  (17, .union 208 800),
  (4, .union 216 800),
  (17, .union 216 992),
  (17, .union 224 771),
  (21, .union 224 792),
  (3, .union 240 770),
  (8, .union 240 771),
  (4, .union 240 808),
  (21, .union 770 976),
  (2, .union 771 776),
  (10, .union 776 816),
  (8, .union 784 968),
  (5, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (3, .score 6),
  (3, .score 8),
  (213, .known 1023),
  (192, .known 1022),
  (192, .known 1019)
]
def tenLeafProof315 : ShapeUnsat 10 tenLeafShape315 [] := .leaf tenLeafCombo315 (by decide +kernel)

def tenLeafShape316 : OmissionShape := [(1,1), (1,3), (2,2)]
private def tenLeafCombo316 : ShapeLPCombo 10 := [
  (24, .unit 0),
  (23, .union 11 280),
  (4, .union 11 552),
  (8, .union 19 800),
  (18, .union 19 992),
  (2, .union 26 280),
  (1, .union 26 296),
  (13, .union 35 304),
  (13, .union 35 976),
  (3, .union 42 960),
  (3, .union 50 552),
  (22, .union 56 960),
  (5, .union 56 992),
  (4, .union 60 304),
  (28, .union 60 960),
  (23, .union 259 296),
  (2, .union 304 552),
  (6, .union 304 560),
  (1, .union 515 536),
  (21, .union 515 784),
  (1, .union 515 960),
  (5, .union 536 776),
  (14, .union 536 968),
  (4, .union 536 992),
  (2, .union 552 560),
  (1, .union 552 960),
  (13, .union 552 968),
  (16, .union 560 776),
  (14, .union 800 976),
  (7, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (4, .score 8),
  (4, .score 9),
  (244, .known 1023),
  (219, .known 1022),
  (219, .known 1019)
]
def tenLeafProof316 : ShapeUnsat 10 tenLeafShape316 [] := .leaf tenLeafCombo316 (by decide +kernel)

def tenLeafShape317 : OmissionShape := [(1,1), (1,3), (3,1)]
private def tenLeafCombo317 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (26, .union 11 968),
  (4, .union 11 992),
  (28, .union 19 976),
  (31, .union 35 960),
  (3, .union 42 960),
  (1, .union 50 960),
  (28, .union 56 992),
  (32, .union 60 960),
  (4, .union 968 976),
  (4, .union 968 992),
  (8, .score 1),
  (4, .score 3),
  (4, .score 4),
  (4, .score 5),
  (8, .score 9),
  (280, .known 1023),
  (252, .known 1022),
  (252, .known 1019)
]
def tenLeafProof317 : ShapeUnsat 10 tenLeafShape317 [] := .leaf tenLeafCombo317 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
