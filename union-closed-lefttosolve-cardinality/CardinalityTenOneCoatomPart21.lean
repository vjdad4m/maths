import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape84 : OmissionShape := [(1,2), (2,0), (2,0), (2,1)]
private def tenOneFix84_1 : List (ℕ × Bool) := []
private def tenOneCombo84_1 : ShapeLPCombo 10 := [
  (34, .unit 0),
  (28, .union 7 608),
  (22, .union 7 896),
  (15, .union 26 100),
  (3, .union 26 102),
  (31, .union 26 896),
  (9, .union 28 98),
  (31, .union 28 898),
  (9, .union 28 900),
  (3, .union 30 896),
  (15, .union 98 896),
  (25, .union 98 992),
  (34, .union 100 920),
  (28, .union 120 536),
  (22, .union 120 900),
  (9, .union 120 992),
  (6, .score 1),
  (6, .score 2),
  (6, .score 3),
  (6, .score 5),
  (9, .score 9),
  (341, .known 1023),
  (307, .known 1022)
]
private def tenOneBranch84_1 : LPProof 10 tenOneShape84 (shapeKnown 10 tenOneShape84) tenOneFix84_1 := .leaf tenOneCombo84_1 (by decide +kernel)
def tenOneProof84 : LPProof 10 tenOneShape84 (shapeKnown 10 tenOneShape84) [] := tenOneBranch84_1
def tenOneShape85 : OmissionShape := [(1,2), (2,0), (2,0), (3,0)]
private def tenOneFix85_1 : List (ℕ × Bool) := []
private def tenOneCombo85_1 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (4, .union 7 28),
  (29, .union 7 120),
  (15, .union 7 896),
  (7, .union 26 100),
  (43, .union 26 896),
  (46, .union 28 98),
  (4, .union 98 896),
  (11, .union 100 896),
  (32, .union 100 900),
  (2, .union 120 896),
  (32, .union 120 898),
  (39, .union 920 992),
  (7, .score 1),
  (7, .score 2),
  (6, .score 3),
  (6, .score 5),
  (9, .score 7),
  (351, .known 1023),
  (316, .known 1022)
]
private def tenOneBranch85_1 : LPProof 10 tenOneShape85 (shapeKnown 10 tenOneShape85) tenOneFix85_1 := .leaf tenOneCombo85_1 (by decide +kernel)
def tenOneProof85 : LPProof 10 tenOneShape85 (shapeKnown 10 tenOneShape85) [] := tenOneBranch85_1
def tenOneShape86 : OmissionShape := [(1,2), (2,0), (2,3)]
private def tenOneFix86_1 : List (ℕ × Bool) := []
private def tenOneCombo86_1 : ShapeLPCombo 10 := [
  (32, .unit 0),
  (33, .union 7 896),
  (6, .union 26 408),
  (23, .union 26 664),
  (4, .union 28 664),
  (25, .union 28 992),
  (7, .union 134 152),
  (4, .union 135 992),
  (7, .union 152 386),
  (29, .union 152 388),
  (9, .union 152 642),
  (7, .union 262 992),
  (4, .union 263 896),
  (19, .union 280 644),
  (12, .union 280 772),
  (20, .union 280 992),
  (22, .union 386 408),
  (7, .union 518 536),
  (4, .union 519 992),
  (12, .union 536 642),
  (29, .union 536 770),
  (4, .union 536 896),
  (6, .union 642 792),
  (1, .union 642 896),
  (9, .union 644 992),
  (15, .union 772 792),
  (1, .union 772 896),
  (7, .union 792 896),
  (7, .score 1),
  (7, .score 2),
  (7, .score 3),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (321, .known 1023),
  (289, .known 1022)
]
private def tenOneBranch86_1 : LPProof 10 tenOneShape86 (shapeKnown 10 tenOneShape86) tenOneFix86_1 := .leaf tenOneCombo86_1 (by decide +kernel)
def tenOneProof86 : LPProof 10 tenOneShape86 (shapeKnown 10 tenOneShape86) [] := tenOneBranch86_1
def tenOneShape87 : OmissionShape := [(1,2), (2,0), (3,2)]
private def tenOneFix87_1 : List (ℕ × Bool) := []
private def tenOneCombo87_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (41, .union 7 536),
  (14, .union 7 992),
  (8, .union 26 280),
  (33, .union 26 992),
  (23, .union 28 280),
  (17, .union 28 992),
  (10, .union 280 992),
  (8, .score 1),
  (8, .score 2),
  (10, .score 3),
  (8, .score 8),
  (8, .score 9),
  (407, .known 1023),
  (366, .known 1022)
]
private def tenOneBranch87_1 : LPProof 10 tenOneShape87 (shapeKnown 10 tenOneShape87) tenOneFix87_1 := .leaf tenOneCombo87_1 (by decide +kernel)
def tenOneProof87 : LPProof 10 tenOneShape87 (shapeKnown 10 tenOneShape87) [] := tenOneBranch87_1

end UnionClosedBoundary.FiniteMask
