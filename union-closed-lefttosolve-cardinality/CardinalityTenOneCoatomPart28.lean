import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape112 : OmissionShape := [(1,3), (5,1)]
private def tenOneFix112_1 : List (ℕ × Bool) := []
private def tenOneCombo112_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .union 14 1008),
  (16, .union 15 1008),
  (8, .score 1),
  (8, .score 2),
  (8, .score 3),
  (12, .score 4),
  (11, .score 9),
  (460, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch112_1 : LPProof 10 tenOneShape112 (shapeKnown 10 tenOneShape112) tenOneFix112_1 := .leaf tenOneCombo112_1 (by decide +kernel)
def tenOneProof112 : LPProof 10 tenOneShape112 (shapeKnown 10 tenOneShape112) [] := tenOneBranch112_1
def tenOneShape113 : OmissionShape := [(1,3), (6,0)]
private def tenOneFix113_1 : List (ℕ × Bool) := []
private def tenOneCombo113_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .union 14 1008),
  (16, .union 15 1008),
  (2, .score 1),
  (2, .score 2),
  (20, .score 3),
  (23, .score 4),
  (460, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch113_1 : LPProof 10 tenOneShape113 (shapeKnown 10 tenOneShape113) tenOneFix113_1 := .leaf tenOneCombo113_1 (by decide +kernel)
def tenOneProof113 : LPProof 10 tenOneShape113 (shapeKnown 10 tenOneShape113) [] := tenOneBranch113_1
def tenOneShape114 : OmissionShape := [(1,4), (2,0), (2,1)]
private def tenOneFix114_1 : List (ℕ × Bool) := []
private def tenOneCombo114_1 : ShapeLPCombo 10 := [
  (29, .unit 0),
  (11, .union 14 104),
  (22, .union 14 114),
  (2, .union 22 100),
  (1, .union 22 120),
  (28, .union 22 896),
  (11, .union 26 98),
  (22, .union 26 102),
  (20, .union 28 106),
  (11, .union 28 112),
  (3, .union 28 524),
  (3, .union 30 104),
  (9, .union 98 116),
  (7, .union 98 608),
  (21, .union 98 898),
  (2, .union 98 900),
  (4, .union 100 114),
  (10, .union 100 608),
  (21, .union 100 896),
  (16, .union 100 912),
  (4, .union 102 900),
  (5, .union 104 522),
  (3, .union 104 524),
  (2, .union 104 530),
  (3, .union 104 532),
  (5, .union 104 536),
  (7, .union 104 608),
  (16, .union 104 992),
  (9, .union 106 898),
  (10, .union 108 896),
  (20, .union 108 912),
  (2, .union 112 518),
  (39, .union 112 904),
  (4, .union 116 898),
  (13, .union 116 992),
  (29, .union 120 900),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (5, .score 5),
  (8, .score 9),
  (288, .known 1023),
  (259, .known 1022)
]
private def tenOneBranch114_1 : LPProof 10 tenOneShape114 (shapeKnown 10 tenOneShape114) tenOneFix114_1 := .leaf tenOneCombo114_1 (by decide +kernel)
def tenOneProof114 : LPProof 10 tenOneShape114 (shapeKnown 10 tenOneShape114) [] := tenOneBranch114_1
def tenOneShape115 : OmissionShape := [(1,4), (2,0), (3,0)]
private def tenOneFix115_1 : List (ℕ × Bool) := []
private def tenOneCombo115_1 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (32, .union 14 112),
  (1, .union 14 992),
  (13, .union 22 116),
  (4, .union 22 120),
  (16, .union 22 992),
  (28, .union 26 100),
  (5, .union 26 114),
  (4, .union 28 98),
  (1, .union 28 100),
  (28, .union 28 896),
  (3, .union 30 100),
  (9, .union 98 120),
  (39, .union 98 904),
  (20, .union 100 896),
  (15, .union 102 108),
  (1, .union 102 114),
  (11, .union 102 898),
  (13, .union 104 898),
  (39, .union 104 900),
  (15, .union 106 898),
  (12, .union 106 992),
  (12, .union 108 896),
  (1, .union 112 896),
  (19, .union 112 912),
  (20, .union 114 912),
  (13, .union 116 120),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (5, .score 5),
  (8, .score 7),
  (296, .known 1023),
  (266, .known 1022)
]
private def tenOneBranch115_1 : LPProof 10 tenOneShape115 (shapeKnown 10 tenOneShape115) tenOneFix115_1 := .leaf tenOneCombo115_1 (by decide +kernel)
def tenOneProof115 : LPProof 10 tenOneShape115 (shapeKnown 10 tenOneShape115) [] := tenOneBranch115_1

end UnionClosedBoundary.FiniteMask
