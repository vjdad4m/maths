import CardinalityFiniteOmissionProofTree

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 45000

def tenLeafShape154 : OmissionShape := [(1,0), (1,0), (4,0), (4,0)]
private def tenLeafCombo154 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (29, .union 60 960),
  (31, .union 61 961),
  (3, .union 62 962),
  (3, .score 1),
  (16, .score 2),
  (16, .score 6),
  (340, .known 1023),
  (304, .known 1022),
  (225, .known 1021)
]
def tenLeafProof154 : ShapeUnsat 10 tenLeafShape154 [] := .leaf tenLeafCombo154 (by decide +kernel)

def tenLeafShape155 : OmissionShape := [(1,0), (1,0), (4,4)]
private def tenLeafCombo155 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (33, .union 67 770),
  (14, .union 131 322),
  (19, .union 131 386),
  (14, .union 194 515),
  (19, .union 194 642),
  (33, .union 259 578),
  (19, .union 322 515),
  (14, .union 386 642),
  (6, .score 0),
  (2, .score 1),
  (6, .score 6),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (328, .known 1023),
  (177, .known 1022),
  (266, .known 1021)
]
def tenLeafProof155 : ShapeUnsat 10 tenLeafShape155 [] := .leaf tenLeafCombo155 (by decide +kernel)

def tenLeafShape156 : OmissionShape := [(1,0), (1,0), (5,3)]
private def tenLeafCombo156 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (9, .score 0),
  (6, .score 1),
  (9, .score 7),
  (9, .score 8),
  (9, .score 9),
  (431, .known 1023),
  (212, .known 1022),
  (271, .known 1021)
]
def tenLeafProof156 : ShapeUnsat 10 tenLeafShape156 [] := .leaf tenLeafCombo156 (by decide +kernel)

def tenLeafShape157 : OmissionShape := [(1,0), (1,0), (6,2)]
private def tenLeafCombo157 : ShapeLPCombo 10 := [
  (37, .unit 0),
  (5, .score 1),
  (16, .score 8),
  (16, .score 9),
  (366, .known 1023),
  (330, .known 1022),
  (230, .known 1021)
]
def tenLeafProof157 : ShapeUnsat 10 tenLeafShape157 [] := .leaf tenLeafCombo157 (by decide +kernel)

def tenLeafShape158 : OmissionShape := [(1,0), (1,0), (7,1)]
private def tenLeafCombo158 : ShapeLPCombo 10 := [
  (33, .unit 0),
  (14, .score 2),
  (19, .score 9),
  (333, .known 1023),
  (300, .known 1022),
  (300, .known 1021)
]
def tenLeafProof158 : ShapeUnsat 10 tenLeafShape158 [] := .leaf tenLeafCombo158 (by decide +kernel)

end UnionClosedBoundary.FiniteMask
