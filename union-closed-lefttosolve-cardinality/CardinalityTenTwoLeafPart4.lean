import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape149 : OmissionShape := [(1,0), (1,0), (3,0), (4,1)]
private def tenLeafCombo149 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (25, .union 28 992),
  (17, .union 29 994),
  (4, .union 30 515),
  (14, .union 30 993),
  (4, .union 31 515),
  (2, .union 31 992),
  (1, .score 0),
  (1, .score 1),
  (16, .score 2),
  (16, .score 9),
  (302, .known 1023),
  (280, .known 1022),
  (284, .known 1021)
]
def tenLeafProof149 : ShapeUnsat 10 tenLeafShape149 [] := .leaf tenLeafCombo149 (by decide +kernel)

def tenLeafShape150 : OmissionShape := [(1,0), (1,0), (3,0), (5,0)]
private def tenLeafCombo150 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (25, .union 28 992),
  (27, .union 29 993),
  (5, .union 30 992),
  (2, .union 30 994),
  (5, .union 31 993),
  (2, .score 1),
  (16, .score 2),
  (16, .score 5),
  (335, .known 1023),
  (299, .known 1022),
  (235, .known 1021)
]
def tenLeafProof150 : ShapeUnsat 10 tenLeafShape150 [] := .leaf tenLeafCombo150 (by decide +kernel)

def tenLeafShape151 : OmissionShape := [(1,0), (1,0), (3,1), (3,1)]
private def tenLeafCombo151 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (3, .union 35 961),
  (5, .union 35 962),
  (28, .union 60 960),
  (3, .union 61 515),
  (5, .union 62 515),
  (26, .union 62 962),
  (3, .score 0),
  (15, .score 5),
  (15, .score 9),
  (335, .known 1023),
  (227, .known 1022),
  (302, .known 1021)
]
def tenLeafProof151 : ShapeUnsat 10 tenLeafShape151 [] := .leaf tenLeafCombo151 (by decide +kernel)

def tenLeafShape152 : OmissionShape := [(1,0), (1,0), (3,1), (4,0)]
private def tenLeafCombo152 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (5, .union 35 962),
  (2, .union 35 963),
  (27, .union 60 960),
  (14, .union 61 962),
  (2, .union 62 960),
  (16, .union 62 961),
  (1, .score 0),
  (1, .score 1),
  (16, .score 5),
  (16, .score 6),
  (307, .known 1023),
  (276, .known 1022),
  (283, .known 1021)
]
def tenLeafProof152 : ShapeUnsat 10 tenLeafShape152 [] := .leaf tenLeafCombo152 (by decide +kernel)

def tenLeafShape153 : OmissionShape := [(1,0), (1,0), (3,5)]
private def tenLeafCombo153 : ShapeLPCombo 10 := [
  (23, .unit 0),
  (12, .union 35 224),
  (15, .union 35 321),
  (9, .union 67 448),
  (18, .union 67 704),
  (10, .union 97 131),
  (5, .union 97 224),
  (2, .union 97 259),
  (5, .union 97 352),
  (7, .union 98 448),
  (18, .union 98 515),
  (13, .union 131 545),
  (3, .union 131 608),
  (23, .union 161 386),
  (4, .union 162 352),
  (21, .union 162 770),
  (2, .union 193 515),
  (21, .union 193 578),
  (25, .union 194 290),
  (4, .union 224 448),
  (23, .union 259 577),
  (3, .union 259 704),
  (2, .union 289 448),
  (21, .union 289 832),
  (8, .union 321 800),
  (7, .union 322 515),
  (19, .union 322 896),
  (2, .union 352 385),
  (2, .union 352 770),
  (8, .union 352 800),
  (21, .union 385 672),
  (2, .union 386 546),
  (20, .union 416 642),
  (4, .union 545 578),
  (5, .union 545 642),
  (23, .union 546 641),
  (17, .union 608 769),
  (5, .union 769 800),
  (2, .union 770 896),
  (3, .score 0),
  (3, .score 1),
  (3, .score 5),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (3, .score 9),
  (235, .known 1023),
  (150, .known 1022),
  (157, .known 1021)
]
def tenLeafProof153 : ShapeUnsat 10 tenLeafShape153 [] := .leaf tenLeafCombo153 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
