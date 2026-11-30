import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape40 : OmissionShape := [(1,0), (3,1), (5,0)]
private def tenOneFix40_1 : List (ℕ × Bool) := []
private def tenOneCombo40_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 30 992),
  (24, .union 31 993),
  (22, .score 1),
  (2, .score 4),
  (24, .score 5),
  (452, .known 1023),
  (405, .known 1022)
]
private def tenOneBranch40_1 : LPProof 10 tenOneShape40 (shapeKnown 10 tenOneShape40) tenOneFix40_1 := .leaf tenOneCombo40_1 (by decide +kernel)
def tenOneProof40 : LPProof 10 tenOneShape40 (shapeKnown 10 tenOneShape40) [] := tenOneBranch40_1
def tenOneShape41 : OmissionShape := [(1,0), (3,2), (4,0)]
private def tenOneFix41_1 : List (ℕ × Bool) := []
private def tenOneCombo41_1 : ShapeLPCombo 10 := [
  (50, .unit 0),
  (2, .union 49 960),
  (10, .union 49 961),
  (40, .union 62 960),
  (3, .score 0),
  (19, .score 4),
  (4, .score 5),
  (23, .score 6),
  (501, .known 1023),
  (347, .known 1022)
]
private def tenOneBranch41_1 : LPProof 10 tenOneShape41 (shapeKnown 10 tenOneShape41) tenOneFix41_1 := .leaf tenOneCombo41_1 (by decide +kernel)
def tenOneProof41 : LPProof 10 tenOneShape41 (shapeKnown 10 tenOneShape41) [] := tenOneBranch41_1
def tenOneShape42 : OmissionShape := [(1,0), (3,6)]
private def tenOneFix42_1 : List (ℕ × Bool) := []
private def tenOneFix42_2 : List (ℕ × Bool) := [(769,false)]
private def tenOneFix42_3 : List (ℕ × Bool) := [(273,false), (769,false)]
private def tenOneCombo42_3 : ShapeLPCombo 10 := [
  (266, .unit 0),
  (64, .union 49 208),
  (148, .union 49 321),
  (94, .union 49 672),
  (148, .union 81 224),
  (158, .union 81 289),
  (69, .union 97 304),
  (237, .union 97 704),
  (89, .union 112 336),
  (59, .union 112 416),
  (89, .union 112 592),
  (160, .union 145 545),
  (146, .union 145 784),
  (74, .union 161 577),
  (232, .union 161 800),
  (222, .union 176 577),
  (15, .union 176 832),
  (153, .union 193 608),
  (153, .union 193 896),
  (89, .union 208 592),
  (84, .union 208 896),
  (89, .union 224 352),
  (64, .union 289 529),
  (84, .union 289 608),
  (89, .union 304 416),
  (79, .union 304 832),
  (12, .union 321 529),
  (146, .union 321 545),
  (74, .union 336 529),
  (74, .union 336 656),
  (148, .union 352 560),
  (163, .union 385 656),
  (143, .union 385 672),
  (155, .union 400 529),
  (81, .union 400 784),
  (89, .union 416 641),
  (10, .union 448 577),
  (217, .union 448 641),
  (10, .union 448 784),
  (89, .union 560 832),
  (5, .union 592 800),
  (54, .union 592 832),
  (30, .score 0),
  (39, .score 4),
  (39, .score 5),
  (39, .score 6),
  (39, .score 7),
  (39, .score 8),
  (39, .score 9),
  (2664, .known 1023),
  (1835, .known 1022),
  (306, .fixed 769 false),
  (306, .fixed 273 false)
]
private def tenOneBranch42_3 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) tenOneFix42_3 := .leaf tenOneCombo42_3 (by decide +kernel)
private def tenOneFix42_4 : List (ℕ × Bool) := [(273,true), (769,false)]
private def tenOneCombo42_4 : ShapeLPCombo 10 := [
  (11, .unit 0),
  (9, .union 49 273),
  (6, .union 81 161),
  (3, .union 81 273),
  (3, .union 97 145),
  (3, .union 97 176),
  (13, .union 97 273),
  (10, .union 112 273),
  (6, .union 145 273),
  (13, .union 161 273),
  (7, .union 176 273),
  (19, .union 193 273),
  (10, .union 208 273),
  (20, .union 224 273),
  (13, .union 225 273),
  (1, .union 240 273),
  (3, .union 273 289),
  (9, .union 273 321),
  (7, .union 273 352),
  (6, .union 273 385),
  (10, .union 273 416),
  (1, .union 273 480),
  (9, .union 273 529),
  (16, .union 273 545),
  (4, .union 273 560),
  (10, .union 273 577),
  (10, .union 273 592),
  (20, .union 273 608),
  (13, .union 273 609),
  (1, .union 273 624),
  (19, .union 273 641),
  (20, .union 273 672),
  (13, .union 273 673),
  (1, .union 273 688),
  (20, .union 273 704),
  (13, .union 273 705),
  (1, .union 273 720),
  (13, .union 273 736),
  (1, .union 273 737),
  (10, .union 273 800),
  (10, .union 273 832),
  (1, .union 273 864),
  (10, .union 273 896),
  (1, .union 273 928),
  (1, .union 273 960),
  (3, .union 289 448),
  (3, .union 289 656),
  (3, .union 352 545),
  (3, .union 385 577),
  (6, .union 448 560),
  (6, .union 577 656),
  (1, .score 0),
  (3, .score 4),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (3, .score 8),
  (1, .score 9),
  (110, .known 1023),
  (76, .known 1022),
  (9, .fixed 769 false),
  (373, .fixed 273 true)
]
private def tenOneBranch42_4 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) tenOneFix42_4 := .leaf tenOneCombo42_4 (by decide +kernel)
private def tenOneBranch42_2 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) tenOneFix42_2 := .split 273 tenOneBranch42_3 tenOneBranch42_4
private def tenOneFix42_5 : List (ℕ × Bool) := [(769,true)]
private def tenOneCombo42_5 : ShapeLPCombo 10 := [
  (11, .unit 0),
  (19, .union 49 769),
  (19, .union 81 769),
  (9, .union 97 304),
  (10, .union 97 769),
  (20, .union 112 769),
  (13, .union 113 769),
  (6, .union 145 289),
  (3, .union 145 336),
  (10, .union 145 769),
  (6, .union 161 577),
  (13, .union 161 769),
  (20, .union 176 769),
  (13, .union 177 769),
  (6, .union 193 273),
  (3, .union 193 672),
  (10, .union 193 769),
  (20, .union 208 769),
  (13, .union 209 769),
  (20, .union 224 769),
  (13, .union 225 769),
  (13, .union 240 769),
  (1, .union 241 769),
  (3, .union 273 769),
  (3, .union 289 769),
  (9, .union 321 769),
  (7, .union 336 769),
  (10, .union 352 769),
  (1, .union 368 769),
  (6, .union 385 592),
  (3, .union 385 769),
  (10, .union 400 769),
  (10, .union 416 769),
  (1, .union 432 769),
  (10, .union 448 769),
  (1, .union 464 769),
  (1, .union 480 769),
  (9, .union 529 769),
  (9, .union 545 769),
  (10, .union 560 769),
  (3, .union 577 769),
  (4, .union 592 769),
  (10, .union 608 769),
  (1, .union 624 769),
  (9, .union 641 769),
  (10, .union 656 769),
  (7, .union 672 769),
  (1, .union 688 769),
  (10, .union 704 769),
  (1, .union 720 769),
  (1, .union 736 769),
  (1, .score 0),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (1, .score 7),
  (3, .score 8),
  (3, .score 9),
  (110, .known 1023),
  (76, .known 1022),
  (376, .fixed 769 true)
]
private def tenOneBranch42_5 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) tenOneFix42_5 := .leaf tenOneCombo42_5 (by decide +kernel)
private def tenOneBranch42_1 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) tenOneFix42_1 := .split 769 tenOneBranch42_2 tenOneBranch42_5
def tenOneProof42 : LPProof 10 tenOneShape42 (shapeKnown 10 tenOneShape42) [] := tenOneBranch42_1
def tenOneShape43 : OmissionShape := [(1,0), (4,0), (4,1)]
private def tenOneFix43_1 : List (ℕ × Bool) := []
private def tenOneCombo43_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 30 993),
  (24, .union 31 992),
  (24, .score 1),
  (22, .score 5),
  (2, .score 9),
  (429, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch43_1 : LPProof 10 tenOneShape43 (shapeKnown 10 tenOneShape43) tenOneFix43_1 := .leaf tenOneCombo43_1 (by decide +kernel)
def tenOneProof43 : LPProof 10 tenOneShape43 (shapeKnown 10 tenOneShape43) [] := tenOneBranch43_1

end UnionClosedBoundary.FiniteMask
