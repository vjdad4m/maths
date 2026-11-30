import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree18Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (1,3)]

def sixTree18Slots : ℕ := 32317006063786732787483167986165934247672855104564411295211192434784875389651628198658630848203283007915896123696526374872179469748833498004809619738940512895767330298673314287688383628803360540071617161855490787738276070034714677967672309625480403756255677927759987312384115899569224247336856041103177134310088600353769116142103474255012755345886955654354346092335934928894160671326704971416324278836224442477904582125975229963325764578358982233365558462214662191793506609296436711069976141653338821756474564033984134510859097433602758227898867410583172350641949766403483499878434745171270436437208769316763960666241
theorem sixTree18Slots_ok : binaryLPSlots 11 sixTree18Shape sixTree18Slots := by decide +kernel

def sixTree18Fix0 : List (ℕ × Bool) := []

def sixTree18Wires0_0 : List (ℕ × MaskRewire 11) := [
  (289, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (296, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (322, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324, [1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10])]

def sixTree18Wires0_1 : List (ℕ × MaskRewire 11) := [
  (328, [1, 2, 3, 0, 4, 6, 5, 7, 8, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (546, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (548, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (552, [1, 2, 3, 0, 4, 5, 6, 7, 9, 8, 10]),
  (577, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (578, [1, 0, 2, 3, 4, 6, 5, 7, 9, 8, 10])]

def sixTree18Wires0_2 : List (ℕ × MaskRewire 11) := [
  (580, [1, 2, 0, 3, 4, 6, 5, 7, 9, 8, 10]),
  (584, [1, 2, 3, 0, 4, 6, 5, 7, 9, 8, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1064, [1, 2, 3, 0, 4, 5, 6, 7, 9, 10, 8]),
  (1089, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8])]

def sixTree18Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1090, [1, 0, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1092, [1, 2, 0, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1096, [1, 2, 3, 0, 4, 6, 5, 7, 9, 10, 8])]

def sixTree18Wires0 : List (ℕ × MaskRewire 11) := sixTree18Wires0_0 ++ sixTree18Wires0_1 ++ sixTree18Wires0_2 ++ sixTree18Wires0_3

def sixTree18Fix1 : List (ℕ × Bool) := (sixTree18Wires0.map (fun q => (q.1,false))) ++ sixTree18Fix0

def sixTree18Wires1_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def sixTree18Wires1_1 : List (ℕ × MaskRewire 11) := [
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def sixTree18Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 9, 10, 8])]

def sixTree18Wires1 : List (ℕ × MaskRewire 11) := sixTree18Wires1_0 ++ sixTree18Wires1_1 ++ sixTree18Wires1_2

def sixTree18Fix2 : List (ℕ × Bool) := (sixTree18Wires1.map (fun q => (q.1,false))) ++ sixTree18Fix1

def sixTree18Wires2_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def sixTree18Wires2_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10])]

def sixTree18Wires2 : List (ℕ × MaskRewire 11) := sixTree18Wires2_0 ++ sixTree18Wires2_1

def sixTree18Fix3 : List (ℕ × Bool) := (sixTree18Wires2.map (fun q => (q.1,false))) ++ sixTree18Fix2

def sixTree18Wires3_0 : List (ℕ × MaskRewire 11) := [
  (769, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (776, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9])]

def sixTree18Wires3_1 : List (ℕ × MaskRewire 11) := [
  (1288, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 10, 8, 9])]

def sixTree18Wires3 : List (ℕ × MaskRewire 11) := sixTree18Wires3_0 ++ sixTree18Wires3_1

def sixTree18Fix4 : List (ℕ × Bool) := (sixTree18Wires3.map (fun q => (q.1,false))) ++ sixTree18Fix3

def sixTree18Wires4_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9])]

def sixTree18Wires4 : List (ℕ × MaskRewire 11) := sixTree18Wires4_0

def sixTree18Fix5 : List (ℕ × Bool) := (sixTree18Wires4.map (fun q => (q.1,false))) ++ sixTree18Fix4

def sixTree18Wires5_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])]

def sixTree18Wires5 : List (ℕ × MaskRewire 11) := sixTree18Wires5_0

def sixTree18Fix6 : List (ℕ × Bool) := (sixTree18Wires5.map (fun q => (q.1,false))) ++ sixTree18Fix5

def sixTree18Wires6_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sixTree18Wires6 : List (ℕ × MaskRewire 11) := sixTree18Wires6_0

def sixTree18Fix7 : List (ℕ × Bool) := (sixTree18Wires6.map (fun q => (q.1,false))) ++ sixTree18Fix6

def sixTree18Wires7_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sixTree18Wires7 : List (ℕ × MaskRewire 11) := sixTree18Wires7_0

def sixTree18Fix8 : List (ℕ × Bool) := (sixTree18Wires7.map (fun q => (q.1,false))) ++ sixTree18Fix7

def sixTree18Wires8_0 : List (ℕ × MaskRewire 11) := [
  (112, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def sixTree18Wires8 : List (ℕ × MaskRewire 11) := sixTree18Wires8_0

def sixTree18Fix9 : List (ℕ × Bool) := (sixTree18Wires8.map (fun q => (q.1,false))) ++ sixTree18Fix8

def sixTree18Wires9_0 : List (ℕ × MaskRewire 11) := [
  (1792, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def sixTree18Wires9 : List (ℕ × MaskRewire 11) := sixTree18Wires9_0

def sixTree18Fix10 : List (ℕ × Bool) := (sixTree18Wires9.map (fun q => (q.1,false))) ++ sixTree18Fix9

def sixTree18Wires10_0 : List (ℕ × MaskRewire 11) := [
  (291, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (293, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (294, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (297, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (298, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (300, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (323, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def sixTree18Wires10_1 : List (ℕ × MaskRewire 11) := [
  (325, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (326, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (329, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (330, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (332, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (549, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10])]

def sixTree18Wires10_2 : List (ℕ × MaskRewire 11) := [
  (550, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (553, [0, 2, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (554, [2, 0, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (556, [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 10]),
  (579, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (581, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (582, [2, 0, 1, 3, 4, 6, 5, 7, 9, 8, 10])]

def sixTree18Wires10_3 : List (ℕ × MaskRewire 11) := [
  (585, [0, 2, 3, 1, 4, 6, 5, 7, 9, 8, 10]),
  (586, [2, 0, 3, 1, 4, 6, 5, 7, 9, 8, 10]),
  (588, [2, 3, 0, 1, 4, 6, 5, 7, 9, 8, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1061, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1062, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1065, [0, 2, 3, 1, 4, 5, 6, 7, 9, 10, 8])]

def sixTree18Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1066, [2, 0, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1068, [2, 3, 0, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1091, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1093, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1094, [2, 0, 1, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1097, [0, 2, 3, 1, 4, 6, 5, 7, 9, 10, 8]),
  (1098, [2, 0, 3, 1, 4, 6, 5, 7, 9, 10, 8])]

def sixTree18Wires10_5 : List (ℕ × MaskRewire 11) := [
  (1100, [2, 3, 0, 1, 4, 6, 5, 7, 9, 10, 8])]

def sixTree18Wires10 : List (ℕ × MaskRewire 11) := sixTree18Wires10_0 ++ sixTree18Wires10_1 ++ sixTree18Wires10_2 ++ sixTree18Wires10_3 ++ sixTree18Wires10_4 ++ sixTree18Wires10_5

def sixTree18Fix11 : List (ℕ × Bool) := (sixTree18Wires10.map (fun q => (q.1,false))) ++ sixTree18Fix10

def sixTree18Wires11_0 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (802, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (804, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (808, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (833, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (834, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (836, [1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10])]

def sixTree18Wires11_1 : List (ℕ × MaskRewire 11) := [
  (840, [1, 2, 3, 0, 4, 6, 5, 7, 8, 9, 10]),
  (1313, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1314, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1316, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1320, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1345, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1346, [1, 0, 2, 3, 4, 6, 5, 7, 8, 10, 9])]

def sixTree18Wires11_2 : List (ℕ × MaskRewire 11) := [
  (1348, [1, 2, 0, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1352, [1, 2, 3, 0, 4, 6, 5, 7, 8, 10, 9]),
  (1569, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1570, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1572, [1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1576, [1, 2, 3, 0, 4, 5, 6, 7, 10, 8, 9]),
  (1601, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9])]

def sixTree18Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1602, [1, 0, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1604, [1, 2, 0, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1608, [1, 2, 3, 0, 4, 6, 5, 7, 10, 8, 9])]

def sixTree18Wires11 : List (ℕ × MaskRewire 11) := sixTree18Wires11_0 ++ sixTree18Wires11_1 ++ sixTree18Wires11_2 ++ sixTree18Wires11_3

def sixTree18Fix12 : List (ℕ × Bool) := (sixTree18Wires11.map (fun q => (q.1,false))) ++ sixTree18Fix11

def sixTree18Fix13 : List (ℕ × Bool) := (801,true) :: sixTree18Fix11

def sixTree18Fix14 : List (ℕ × Bool) := (291,true) :: sixTree18Fix10

def sixTree18Fix15 : List (ℕ × Bool) := (1792,true) :: sixTree18Fix9

def sixTree18Fix16 : List (ℕ × Bool) := (112,true) :: sixTree18Fix8

def sixTree18Fix17 : List (ℕ × Bool) := (352,true) :: sixTree18Fix7

def sixTree18Fix18 : List (ℕ × Bool) := (97,true) :: sixTree18Fix6

def sixTree18Fix19 : List (ℕ × Bool) := (7,true) :: sixTree18Fix5

def sixTree18Fix20 : List (ℕ × Bool) := (800,true) :: sixTree18Fix4

def sixTree18Fix21 : List (ℕ × Bool) := (769,true) :: sixTree18Fix3

def sixTree18Fix22 : List (ℕ × Bool) := (35,true) :: sixTree18Fix2

def sixTree18Fix23 : List (ℕ × Bool) := (259,true) :: sixTree18Fix1

def sixTree18Fix24 : List (ℕ × Bool) := (289,true) :: sixTree18Fix0

end UnionClosedBoundary.FiniteMask
