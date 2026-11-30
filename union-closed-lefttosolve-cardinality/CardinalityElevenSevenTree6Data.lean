import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,2), (2,0)]

def sevenTree6Slots : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470612538436111131828294819742745875729770474172716381855687942488926380541680633381330100564332798613864248883512056749448500652833963541876430116413760578109480468866739629625444249040346720196441776071943763870178593048357452973255826534344283123442826021842704158644355067383650807647610804047550706382856507366282169684524284347485143450172658965097427089922196382769800733191909374151610325679640755834048697334517338046356380465033135242518401788687371580960242672961424321351612972261230287056975232246476588916319819418117076790339713
theorem sevenTree6Slots_ok : binaryLPSlots 11 sevenTree6Shape sevenTree6Slots := by decide +kernel

def sevenTree6Fix0 : List (ℕ × Bool) := []

def sevenTree6Wires0_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree6Wires0_1 : List (ℕ × MaskRewire 11) := [
  (146, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (161, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (162, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (164, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (168, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def sevenTree6Wires0_2 : List (ℕ × MaskRewire 11) := [
  (176, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 6, 8, 7, 9, 10])]

def sevenTree6Wires0_3 : List (ℕ × MaskRewire 11) := [
  (273, [0, 2, 3, 4, 1, 5, 6, 8, 7, 9, 10]),
  (274, [2, 0, 3, 4, 1, 5, 6, 8, 7, 9, 10]),
  (276, [2, 3, 0, 4, 1, 5, 6, 8, 7, 9, 10]),
  (280, [2, 3, 4, 0, 1, 5, 6, 8, 7, 9, 10]),
  (289, [0, 2, 3, 4, 5, 1, 6, 8, 7, 9, 10]),
  (290, [2, 0, 3, 4, 5, 1, 6, 8, 7, 9, 10]),
  (292, [2, 3, 0, 4, 5, 1, 6, 8, 7, 9, 10])]

def sevenTree6Wires0_4 : List (ℕ × MaskRewire 11) := [
  (296, [2, 3, 4, 0, 5, 1, 6, 8, 7, 9, 10]),
  (304, [2, 3, 4, 5, 0, 1, 6, 8, 7, 9, 10])]

def sevenTree6Wires0 : List (ℕ × MaskRewire 11) := sevenTree6Wires0_0 ++ sevenTree6Wires0_1 ++ sevenTree6Wires0_2 ++ sevenTree6Wires0_3 ++ sevenTree6Wires0_4

def sevenTree6Fix1 : List (ℕ × Bool) := (sevenTree6Wires0.map (fun q => (q.1,false))) ++ sevenTree6Fix0

def sevenTree6Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree6Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sevenTree6Wires1_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def sevenTree6Wires1 : List (ℕ × MaskRewire 11) := sevenTree6Wires1_0 ++ sevenTree6Wires1_1 ++ sevenTree6Wires1_2

def sevenTree6Fix2 : List (ℕ × Bool) := (sevenTree6Wires1.map (fun q => (q.1,false))) ++ sevenTree6Fix1

def sevenTree6Wires2_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (400, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (416, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def sevenTree6Wires2 : List (ℕ × MaskRewire 11) := sevenTree6Wires2_0

def sevenTree6Fix3 : List (ℕ × Bool) := (sevenTree6Wires2.map (fun q => (q.1,false))) ++ sevenTree6Fix2

def sevenTree6Wires3_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (1568, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def sevenTree6Wires3 : List (ℕ × MaskRewire 11) := sevenTree6Wires3_0

def sevenTree6Fix4 : List (ℕ × Bool) := (sevenTree6Wires3.map (fun q => (q.1,false))) ++ sevenTree6Fix3

def sevenTree6Wires4_0 : List (ℕ × MaskRewire 11) := [
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1792, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def sevenTree6Wires4 : List (ℕ × MaskRewire 11) := sevenTree6Wires4_0

def sevenTree6Fix5 : List (ℕ × Bool) := (sevenTree6Wires4.map (fun q => (q.1,false))) ++ sevenTree6Fix4

def sevenTree6Wires5_0 : List (ℕ × MaskRewire 11) := [
  (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def sevenTree6Wires5 : List (ℕ × MaskRewire 11) := sevenTree6Wires5_0

def sevenTree6Fix6 : List (ℕ × Bool) := (sevenTree6Wires5.map (fun q => (q.1,false))) ++ sevenTree6Fix5

def sevenTree6Wires6_0 : List (ℕ × MaskRewire 11) := [
  (135, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (139, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (141, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (142, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (147, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (149, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (150, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree6Wires6_1 : List (ℕ × MaskRewire 11) := [
  (153, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (154, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (156, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (165, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (166, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (169, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sevenTree6Wires6_2 : List (ℕ × MaskRewire 11) := [
  (170, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (172, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (177, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (178, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (180, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (184, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10]),
  (263, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def sevenTree6Wires6_3 : List (ℕ × MaskRewire 11) := [
  (267, [0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (269, [0, 3, 1, 2, 4, 5, 6, 8, 7, 9, 10]),
  (270, [3, 0, 1, 2, 4, 5, 6, 8, 7, 9, 10]),
  (275, [0, 1, 3, 4, 2, 5, 6, 8, 7, 9, 10]),
  (277, [0, 3, 1, 4, 2, 5, 6, 8, 7, 9, 10]),
  (278, [3, 0, 1, 4, 2, 5, 6, 8, 7, 9, 10]),
  (281, [0, 3, 4, 1, 2, 5, 6, 8, 7, 9, 10])]

def sevenTree6Wires6_4 : List (ℕ × MaskRewire 11) := [
  (282, [3, 0, 4, 1, 2, 5, 6, 8, 7, 9, 10]),
  (284, [3, 4, 0, 1, 2, 5, 6, 8, 7, 9, 10]),
  (291, [0, 1, 3, 4, 5, 2, 6, 8, 7, 9, 10]),
  (293, [0, 3, 1, 4, 5, 2, 6, 8, 7, 9, 10]),
  (294, [3, 0, 1, 4, 5, 2, 6, 8, 7, 9, 10]),
  (297, [0, 3, 4, 1, 5, 2, 6, 8, 7, 9, 10]),
  (298, [3, 0, 4, 1, 5, 2, 6, 8, 7, 9, 10])]

def sevenTree6Wires6_5 : List (ℕ × MaskRewire 11) := [
  (300, [3, 4, 0, 1, 5, 2, 6, 8, 7, 9, 10]),
  (305, [0, 3, 4, 5, 1, 2, 6, 8, 7, 9, 10]),
  (306, [3, 0, 4, 5, 1, 2, 6, 8, 7, 9, 10]),
  (308, [3, 4, 0, 5, 1, 2, 6, 8, 7, 9, 10]),
  (312, [3, 4, 5, 0, 1, 2, 6, 8, 7, 9, 10])]

def sevenTree6Wires6 : List (ℕ × MaskRewire 11) := sevenTree6Wires6_0 ++ sevenTree6Wires6_1 ++ sevenTree6Wires6_2 ++ sevenTree6Wires6_3 ++ sevenTree6Wires6_4 ++ sevenTree6Wires6_5

def sevenTree6Fix7 : List (ℕ × Bool) := (sevenTree6Wires6.map (fun q => (q.1,false))) ++ sevenTree6Fix6

def sevenTree6Wires7_0 : List (ℕ × MaskRewire 11) := [
  (143, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (151, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (155, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (157, [0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10]),
  (158, [4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]),
  (167, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]),
  (171, [0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires7_1 : List (ℕ × MaskRewire 11) := [
  (173, [0, 4, 1, 2, 5, 3, 6, 7, 8, 9, 10]),
  (174, [4, 0, 1, 2, 5, 3, 6, 7, 8, 9, 10]),
  (179, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (181, [0, 4, 1, 5, 2, 3, 6, 7, 8, 9, 10]),
  (182, [4, 0, 1, 5, 2, 3, 6, 7, 8, 9, 10]),
  (185, [0, 4, 5, 1, 2, 3, 6, 7, 8, 9, 10]),
  (186, [4, 0, 5, 1, 2, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires7_2 : List (ℕ × MaskRewire 11) := [
  (188, [4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10]),
  (271, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (279, [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (283, [0, 1, 4, 2, 3, 5, 6, 8, 7, 9, 10]),
  (285, [0, 4, 1, 2, 3, 5, 6, 8, 7, 9, 10]),
  (286, [4, 0, 1, 2, 3, 5, 6, 8, 7, 9, 10]),
  (295, [0, 1, 2, 4, 5, 3, 6, 8, 7, 9, 10])]

def sevenTree6Wires7_3 : List (ℕ × MaskRewire 11) := [
  (299, [0, 1, 4, 2, 5, 3, 6, 8, 7, 9, 10]),
  (301, [0, 4, 1, 2, 5, 3, 6, 8, 7, 9, 10]),
  (302, [4, 0, 1, 2, 5, 3, 6, 8, 7, 9, 10]),
  (307, [0, 1, 4, 5, 2, 3, 6, 8, 7, 9, 10]),
  (309, [0, 4, 1, 5, 2, 3, 6, 8, 7, 9, 10]),
  (310, [4, 0, 1, 5, 2, 3, 6, 8, 7, 9, 10]),
  (313, [0, 4, 5, 1, 2, 3, 6, 8, 7, 9, 10])]

def sevenTree6Wires7_4 : List (ℕ × MaskRewire 11) := [
  (314, [4, 0, 5, 1, 2, 3, 6, 8, 7, 9, 10]),
  (316, [4, 5, 0, 1, 2, 3, 6, 8, 7, 9, 10])]

def sevenTree6Wires7 : List (ℕ × MaskRewire 11) := sevenTree6Wires7_0 ++ sevenTree6Wires7_1 ++ sevenTree6Wires7_2 ++ sevenTree6Wires7_3 ++ sevenTree6Wires7_4

def sevenTree6Fix8 : List (ℕ × Bool) := (sevenTree6Wires7.map (fun q => (q.1,false))) ++ sevenTree6Fix7

def sevenTree6Fix9 : List (ℕ × Bool) := (143,true) :: sevenTree6Fix7

def sevenTree6Fix10 : List (ℕ × Bool) := (135,true) :: sevenTree6Fix6

def sevenTree6Fix11 : List (ℕ × Bool) := (448,true) :: sevenTree6Fix5

def sevenTree6Fix12 : List (ℕ × Bool) := (1664,true) :: sevenTree6Fix4

def sevenTree6Fix13 : List (ℕ × Bool) := (1537,true) :: sevenTree6Fix3

def sevenTree6Fix14 : List (ℕ × Bool) := (385,true) :: sevenTree6Fix2

def sevenTree6Fix15 : List (ℕ × Bool) := (7,true) :: sevenTree6Fix1

def sevenTree6Wires15_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires15_1 : List (ℕ × MaskRewire 11) := [
  (37, [0, 2, 1, 4, 5, 3, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires15 : List (ℕ × MaskRewire 11) := sevenTree6Wires15_0 ++ sevenTree6Wires15_1

def sevenTree6Fix16 : List (ℕ × Bool) := (sevenTree6Wires15.map (fun q => (q.1,false))) ++ sevenTree6Fix15

def sevenTree6Wires16_0 : List (ℕ × MaskRewire 11) := [
  (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (44, [1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (49, [0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10])]

def sevenTree6Wires16_1 : List (ℕ × MaskRewire 11) := [
  (50, [1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 10])]

def sevenTree6Wires16 : List (ℕ × MaskRewire 11) := sevenTree6Wires16_0 ++ sevenTree6Wires16_1

def sevenTree6Fix17 : List (ℕ × Bool) := (sevenTree6Wires16.map (fun q => (q.1,false))) ++ sevenTree6Fix16

def sevenTree6Fix18 : List (ℕ × Bool) := (25,true) :: sevenTree6Fix16

def sevenTree6Fix19 : List (ℕ × Bool) := (11,true) :: sevenTree6Fix15

def sevenTree6Fix20 : List (ℕ × Bool) := (131,true) :: sevenTree6Fix0

def sevenTree6Wires20_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (25, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (37, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires20_1 : List (ℕ × MaskRewire 11) := [
  (38, [1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10]),
  (41, [0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (42, [1, 0, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (49, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (50, [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10])]

def sevenTree6Wires20 : List (ℕ × MaskRewire 11) := sevenTree6Wires20_0 ++ sevenTree6Wires20_1

def sevenTree6Fix21 : List (ℕ × Bool) := (sevenTree6Wires20.map (fun q => (q.1,false))) ++ sevenTree6Fix20

def sevenTree6Fix22 : List (ℕ × Bool) := (13,true) :: sevenTree6Fix20

end UnionClosedBoundary.FiniteMask
