import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape195 : OmissionShape := [(1,0), (1,1), (5,2)]
private def tenLeafCombo195 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (17, .union 7 1016),
  (2, .score 0),
  (15, .score 2),
  (12, .score 8),
  (5, .score 9),
  (332, .known 1023),
  (267, .known 1022),
  (314, .known 1021)
]
def tenLeafProof195 : ShapeUnsat 10 tenLeafShape195 [] := .leaf tenLeafCombo195 (by decide +kernel)

def tenLeafShape196 : OmissionShape := [(1,0), (1,1), (6,1)]
private def tenLeafCombo196 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (17, .union 7 1016),
  (1, .score 0),
  (16, .score 2),
  (14, .score 3),
  (3, .score 9),
  (323, .known 1023),
  (287, .known 1022),
  (306, .known 1021)
]
def tenLeafProof196 : ShapeUnsat 10 tenLeafShape196 [] := .leaf tenLeafCombo196 (by decide +kernel)

def tenLeafShape197 : OmissionShape := [(1,0), (1,1), (7,0)]
private def tenLeafCombo197 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (17, .union 7 1016),
  (1, .score 0),
  (16, .score 2),
  (17, .score 3),
  (323, .known 1023),
  (287, .known 1022),
  (306, .known 1021)
]
def tenLeafProof197 : ShapeUnsat 10 tenLeafShape197 [] := .leaf tenLeafCombo197 (by decide +kernel)

def tenLeafShape203 : OmissionShape := [(1,0), (1,2), (2,0), (2,0), (2,0)]
private def tenLeafCombo203 : ShapeLPCombo 10 := [
  (23, .unit 0),
  (17, .union 13 769),
  (2, .union 14 52),
  (2, .union 14 196),
  (3, .union 14 241),
  (1, .union 14 776),
  (11, .union 14 816),
  (14, .union 14 960),
  (19, .union 15 49),
  (1, .union 49 60),
  (14, .union 49 197),
  (6, .union 49 201),
  (4, .union 49 772),
  (4, .union 49 776),
  (12, .union 52 57),
  (18, .union 52 960),
  (11, .union 53 56),
  (10, .union 53 200),
  (22, .union 56 193),
  (8, .union 57 816),
  (1, .union 193 204),
  (5, .union 193 772),
  (21, .union 193 776),
  (14, .union 196 241),
  (17, .union 196 961),
  (6, .union 197 769),
  (16, .union 200 772),
  (7, .union 200 816),
  (14, .union 201 816),
  (24, .union 240 769),
  (16, .union 240 773),
  (8, .union 241 772),
  (1, .union 769 780),
  (4, .union 773 777),
  (7, .union 776 961),
  (16, .union 777 817),
  (8, .union 817 960),
  (2, .score 0),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (4, .score 6),
  (4, .score 8),
  (225, .known 1023),
  (165, .known 1022),
  (203, .known 1021)
]
def tenLeafProof203 : ShapeUnsat 10 tenLeafShape203 [] := .leaf tenLeafCombo203 (by decide +kernel)

def tenLeafShape204 : OmissionShape := [(1,0), (1,2), (2,0), (2,2)]
private def tenLeafCombo204 : ShapeLPCombo 10 := [
  (25, .unit 0),
  (22, .union 13 304),
  (30, .union 14 49),
  (6, .union 14 560),
  (5, .union 15 304),
  (12, .union 15 305),
  (8, .union 15 521),
  (16, .union 49 517),
  (3, .union 49 776),
  (6, .union 49 960),
  (35, .union 52 960),
  (22, .union 53 769),
  (3, .union 53 772),
  (9, .union 56 261),
  (10, .union 56 265),
  (13, .union 56 305),
  (3, .union 56 524),
  (15, .union 57 561),
  (10, .union 57 961),
  (3, .union 261 268),
  (10, .union 261 561),
  (12, .union 265 560),
  (8, .union 304 521),
  (6, .union 517 521),
  (18, .union 560 961),
  (2, .score 0),
  (5, .score 2),
  (5, .score 3),
  (5, .score 4),
  (5, .score 8),
  (5, .score 9),
  (250, .known 1023),
  (190, .known 1022),
  (225, .known 1021)
]
def tenLeafProof204 : ShapeUnsat 10 tenLeafShape204 [] := .leaf tenLeafCombo204 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
