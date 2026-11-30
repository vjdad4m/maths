import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape189 : OmissionShape := [(1,0), (1,1), (2,2), (3,0)]
private def tenLeafCombo189 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (7, .union 7 97),
  (15, .union 7 897),
  (5, .union 7 928),
  (12, .union 7 960),
  (3, .union 37 121),
  (24, .union 38 928),
  (3, .union 69 120),
  (23, .union 70 896),
  (17, .union 97 960),
  (38, .union 120 896),
  (9, .union 120 897),
  (3, .union 120 900),
  (26, .union 121 897),
  (3, .score 0),
  (8, .score 2),
  (5, .score 5),
  (5, .score 6),
  (8, .score 7),
  (290, .known 1023),
  (206, .known 1022),
  (261, .known 1021)
]
def tenLeafProof189 : ShapeUnsat 10 tenLeafShape189 [] := .leaf tenLeafCombo189 (by decide +kernel)

def tenLeafShape191 : OmissionShape := [(1,0), (1,1), (3,0), (3,1)]
private def tenLeafCombo191 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (31, .union 7 56),
  (3, .union 7 518),
  (39, .union 7 960),
  (8, .union 56 960),
  (2, .union 56 961),
  (32, .union 57 961),
  (2, .score 0),
  (5, .score 2),
  (12, .score 3),
  (12, .score 9),
  (307, .known 1023),
  (241, .known 1022),
  (276, .known 1021)
]
def tenLeafProof191 : ShapeUnsat 10 tenLeafShape191 [] := .leaf tenLeafCombo191 (by decide +kernel)

def tenLeafShape192 : OmissionShape := [(1,0), (1,1), (3,0), (4,0)]
private def tenLeafCombo192 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (4, .union 7 56),
  (28, .union 7 57),
  (40, .union 7 960),
  (6, .union 56 960),
  (31, .union 56 961),
  (3, .union 60 960),
  (2, .score 0),
  (5, .score 2),
  (12, .score 3),
  (12, .score 6),
  (310, .known 1023),
  (236, .known 1022),
  (279, .known 1021)
]
def tenLeafProof192 : ShapeUnsat 10 tenLeafShape192 [] := .leaf tenLeafCombo192 (by decide +kernel)

def tenLeafShape193 : OmissionShape := [(1,0), (1,1), (3,4)]
private def tenLeafCombo193 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (25, .union 7 448),
  (4, .union 7 896),
  (4, .union 70 385),
  (25, .union 70 577),
  (4, .union 134 448),
  (25, .union 134 769),
  (4, .union 193 704),
  (4, .union 193 769),
  (21, .union 193 832),
  (27, .union 262 641),
  (2, .union 262 704),
  (4, .union 321 385),
  (25, .union 321 896),
  (14, .union 385 518),
  (2, .union 385 641),
  (4, .union 385 704),
  (14, .union 518 704),
  (4, .union 577 832),
  (4, .union 704 832),
  (4, .score 0),
  (8, .score 2),
  (4, .score 6),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (287, .known 1023),
  (181, .known 1022),
  (259, .known 1021)
]
def tenLeafProof193 : ShapeUnsat 10 tenLeafShape193 [] := .leaf tenLeafCombo193 (by decide +kernel)

def tenLeafShape194 : OmissionShape := [(1,0), (1,1), (4,3)]
private def tenLeafCombo194 : ShapeLPCombo 10 := [
  (32, .unit 0),
  (32, .union 7 641),
  (10, .union 134 385),
  (23, .union 385 769),
  (2, .score 0),
  (12, .score 2),
  (5, .score 7),
  (7, .score 8),
  (7, .score 9),
  (324, .known 1023),
  (254, .known 1022),
  (292, .known 1021)
]
def tenLeafProof194 : ShapeUnsat 10 tenLeafShape194 [] := .leaf tenLeafCombo194 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
