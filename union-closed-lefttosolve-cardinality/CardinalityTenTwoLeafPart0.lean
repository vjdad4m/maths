import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape127 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (2,0), (2,0)]
private def tenLeafCombo127 : ShapeLPCombo 10 := [
  (23, .unit 0),
  (25, .union 13 240),
  (11, .union 13 960),
  (1, .union 13 961),
  (14, .union 14 49),
  (17, .union 14 193),
  (3, .union 14 241),
  (10, .union 14 816),
  (4, .union 14 817),
  (9, .union 15 770),
  (7, .union 15 771),
  (18, .union 15 960),
  (2, .union 49 194),
  (12, .union 49 195),
  (11, .union 49 770),
  (18, .union 50 206),
  (12, .union 50 782),
  (20, .union 50 962),
  (1, .union 51 770),
  (28, .union 51 780),
  (7, .union 51 782),
  (6, .union 60 194),
  (16, .union 60 769),
  (8, .union 60 770),
  (3, .union 61 193),
  (21, .union 62 194),
  (16, .union 193 770),
  (2, .union 193 816),
  (1, .union 194 781),
  (19, .union 194 816),
  (23, .union 195 818),
  (28, .union 204 771),
  (5, .union 240 770),
  (22, .union 242 769),
  (3, .score 0),
  (1, .score 1),
  (5, .score 2),
  (4, .score 4),
  (5, .score 6),
  (5, .score 8),
  (225, .known 1023),
  (149, .known 1022),
  (181, .known 1021)
]
def tenLeafProof127 : ShapeUnsat 10 tenLeafShape127 [] := .leaf tenLeafCombo127 (by decide +kernel)

def tenLeafShape128 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (2,2)]
private def tenLeafCombo128 : ShapeLPCombo 10 := [
  (24, .unit 0),
  (9, .union 13 51),
  (9, .union 13 304),
  (20, .union 13 770),
  (3, .union 13 961),
  (7, .union 14 305),
  (24, .union 14 306),
  (21, .union 14 560),
  (1, .union 14 561),
  (2, .union 14 960),
  (2, .union 15 259),
  (16, .union 15 304),
  (8, .union 15 515),
  (18, .union 15 562),
  (13, .union 49 268),
  (23, .union 49 270),
  (7, .union 49 515),
  (3, .union 50 524),
  (3, .union 50 526),
  (25, .union 50 960),
  (24, .union 50 962),
  (11, .union 51 268),
  (6, .union 51 269),
  (14, .union 51 526),
  (6, .union 51 769),
  (23, .union 60 259),
  (1, .union 60 515),
  (21, .union 62 515),
  (16, .union 259 524),
  (2, .score 0),
  (1, .score 1),
  (5, .score 2),
  (5, .score 4),
  (5, .score 8),
  (6, .score 9),
  (240, .known 1023),
  (170, .known 1022),
  (206, .known 1021)
]
def tenLeafProof128 : ShapeUnsat 10 tenLeafShape128 [] := .leaf tenLeafCombo128 (by decide +kernel)

def tenLeafShape129 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (3,1)]
private def tenLeafCombo129 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (12, .union 13 49),
  (30, .union 13 51),
  (1, .union 13 60),
  (4, .union 13 960),
  (1, .union 14 60),
  (4, .union 14 524),
  (6, .union 14 960),
  (43, .union 14 962),
  (23, .union 15 60),
  (8, .union 15 961),
  (7, .union 49 515),
  (2, .union 49 560),
  (23, .union 49 961),
  (52, .union 50 960),
  (4, .score 0),
  (3, .score 1),
  (7, .score 2),
  (7, .score 4),
  (10, .score 9),
  (301, .known 1023),
  (200, .known 1022),
  (221, .known 1021)
]
def tenLeafProof129 : ShapeUnsat 10 tenLeafShape129 [] := .leaf tenLeafCombo129 (by decide +kernel)

def tenLeafShape130 : OmissionShape := [(1,0), (1,0), (2,0), (2,0), (4,0)]
private def tenLeafCombo130 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (4, .union 13 49),
  (37, .union 13 50),
  (8, .union 13 962),
  (3, .union 14 51),
  (42, .union 14 961),
  (27, .union 15 962),
  (49, .union 49 960),
  (12, .union 50 60),
  (14, .union 51 60),
  (15, .union 51 960),
  (3, .score 0),
  (4, .score 1),
  (7, .score 2),
  (7, .score 4),
  (10, .score 6),
  (304, .known 1023),
  (218, .known 1022),
  (205, .known 1021)
]
def tenLeafProof130 : ShapeUnsat 10 tenLeafShape130 [] := .leaf tenLeafCombo130 (by decide +kernel)

def tenLeafShape131 : OmissionShape := [(1,0), (1,0), (2,0), (2,1), (2,1)]
private def tenLeafCombo131 : ShapeLPCombo 10 := [
  (26, .unit 0),
  (21, .union 13 67),
  (1, .union 13 76),
  (7, .union 13 113),
  (5, .union 13 115),
  (21, .union 13 515),
  (1, .union 13 524),
  (7, .union 13 897),
  (5, .union 13 899),
  (4, .union 14 76),
  (27, .union 14 114),
  (2, .union 14 524),
  (16, .union 14 896),
  (11, .union 14 898),
  (34, .union 15 113),
  (2, .union 15 524),
  (33, .union 15 897),
  (16, .union 112 898),
  (21, .union 112 899),
  (21, .union 115 896),
  (2, .score 1),
  (5, .score 2),
  (10, .score 6),
  (10, .score 9),
  (262, .known 1023),
  (229, .known 1022),
  (200, .known 1021)
]
def tenLeafProof131 : ShapeUnsat 10 tenLeafShape131 [] := .leaf tenLeafCombo131 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
