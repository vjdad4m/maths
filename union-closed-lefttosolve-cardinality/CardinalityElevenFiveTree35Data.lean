import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,2), (1,4)]

def fiveTree35Slots : ℕ := 32316514871680789175525045139884799439465280668443092999949242366389634487330855883846586030030398401960792486018714473454285413723248079938391396845022528058005743807716485068055880414958177399638496644403070317053443975403469923601163770036648785322219965139239450961054885744186918891152103666529832141537126684919295528557318742291873104123384330641756491076210344615313961460117330350854048747360103808483817767443977670629399222108261625666545500294456107647081420912959475404532259167818975808715122628654311928548121477025636240237993445286468146715776826606560540147647299927450670395789691642823885155991681
theorem fiveTree35Slots_ok : binaryLPSlots 11 fiveTree35Shape fiveTree35Slots := by decide +kernel

def fiveTree35Fix0 : List (ℕ × Bool) := []

def fiveTree35Wires0_0 : List (ℕ × MaskRewire 11) := [
  (145, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (146, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (148, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (162, [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (164, [1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (273, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def fiveTree35Wires0_1 : List (ℕ × MaskRewire 11) := [
  (274, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (276, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (289, [0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (290, [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (292, [1, 2, 0, 3, 5, 4, 6, 8, 7, 9, 10]),
  (529, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (530, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10])]

def fiveTree35Wires0_2 : List (ℕ × MaskRewire 11) := [
  (532, [1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10]),
  (545, [0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10]),
  (546, [1, 0, 2, 3, 5, 4, 6, 8, 9, 7, 10]),
  (548, [1, 2, 0, 3, 5, 4, 6, 8, 9, 7, 10]),
  (1041, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1042, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1044, [1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree35Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1057, [0, 1, 2, 3, 5, 4, 6, 8, 9, 10, 7]),
  (1058, [1, 0, 2, 3, 5, 4, 6, 8, 9, 10, 7]),
  (1060, [1, 2, 0, 3, 5, 4, 6, 8, 9, 10, 7])]

def fiveTree35Wires0 : List (ℕ × MaskRewire 11) := fiveTree35Wires0_0 ++ fiveTree35Wires0_1 ++ fiveTree35Wires0_2 ++ fiveTree35Wires0_3

def fiveTree35Fix1 : List (ℕ × Bool) := (fiveTree35Wires0.map (fun q => (q.1,false))) ++ fiveTree35Fix0

def fiveTree35Wires1_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (642, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (644, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (769, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10])]

def fiveTree35Wires1_1 : List (ℕ × MaskRewire 11) := [
  (770, [1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (772, [1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1153, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1154, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1156, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8])]

def fiveTree35Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1284, [1, 2, 0, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveTree35Wires1 : List (ℕ × MaskRewire 11) := fiveTree35Wires1_0 ++ fiveTree35Wires1_1 ++ fiveTree35Wires1_2

def fiveTree35Fix2 : List (ℕ × Bool) := (fiveTree35Wires1.map (fun q => (q.1,false))) ++ fiveTree35Fix1

def fiveTree35Wires2_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10])]

def fiveTree35Wires2_1 : List (ℕ × MaskRewire 11) := [
  (517, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree35Wires2 : List (ℕ × MaskRewire 11) := fiveTree35Wires2_0 ++ fiveTree35Wires2_1

def fiveTree35Fix3 : List (ℕ × Bool) := (fiveTree35Wires2.map (fun q => (q.1,false))) ++ fiveTree35Fix2

def fiveTree35Wires3_0 : List (ℕ × MaskRewire 11) := [
  (400, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (656, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10]),
  (784, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (800, [0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10]),
  (1168, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree35Wires3_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8]),
  (1296, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1312, [0, 1, 2, 3, 5, 4, 6, 9, 7, 10, 8]),
  (1552, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1568, [0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8])]

def fiveTree35Wires3 : List (ℕ × MaskRewire 11) := fiveTree35Wires3_0 ++ fiveTree35Wires3_1

def fiveTree35Fix4 : List (ℕ × Bool) := (fiveTree35Wires3.map (fun q => (q.1,false))) ++ fiveTree35Fix3

def fiveTree35Wires4_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10])]

def fiveTree35Wires4 : List (ℕ × MaskRewire 11) := fiveTree35Wires4_0

def fiveTree35Fix5 : List (ℕ × Bool) := (fiveTree35Wires4.map (fun q => (q.1,false))) ++ fiveTree35Fix4

def fiveTree35Wires5_0 : List (ℕ × MaskRewire 11) := [
  (896, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1792, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9])]

def fiveTree35Wires5 : List (ℕ × MaskRewire 11) := fiveTree35Wires5_0

def fiveTree35Fix6 : List (ℕ × Bool) := (fiveTree35Wires5.map (fun q => (q.1,false))) ++ fiveTree35Fix5

def fiveTree35Wires6_0 : List (ℕ × MaskRewire 11) := [
  (176, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (304, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (560, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1072, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree35Wires6 : List (ℕ × MaskRewire 11) := fiveTree35Wires6_0

def fiveTree35Fix7 : List (ℕ × Bool) := (fiveTree35Wires6.map (fun q => (q.1,false))) ++ fiveTree35Fix6

def fiveTree35Wires7_0 : List (ℕ × MaskRewire 11) := [
  (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree35Wires7 : List (ℕ × MaskRewire 11) := fiveTree35Wires7_0

def fiveTree35Fix8 : List (ℕ × Bool) := (fiveTree35Wires7.map (fun q => (q.1,false))) ++ fiveTree35Fix7

def fiveTree35Wires8_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree35Wires8 : List (ℕ × MaskRewire 11) := fiveTree35Wires8_0

def fiveTree35Fix9 : List (ℕ × Bool) := (fiveTree35Wires8.map (fun q => (q.1,false))) ++ fiveTree35Fix8

def fiveTree35Wires9_0 : List (ℕ × MaskRewire 11) := [
  (56, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree35Wires9 : List (ℕ × MaskRewire 11) := fiveTree35Wires9_0

def fiveTree35Fix10 : List (ℕ × Bool) := (fiveTree35Wires9.map (fun q => (q.1,false))) ++ fiveTree35Fix9

def fiveTree35Wires10_0 : List (ℕ × MaskRewire 11) := [
  (401, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (402, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (404, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (417, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (418, [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (420, [1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (657, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveTree35Wires10_1 : List (ℕ × MaskRewire 11) := [
  (658, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (660, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (673, [0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10]),
  (674, [1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10]),
  (676, [1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 10]),
  (785, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (786, [1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10])]

def fiveTree35Wires10_2 : List (ℕ × MaskRewire 11) := [
  (788, [1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10]),
  (801, [0, 1, 2, 3, 5, 4, 6, 9, 7, 8, 10]),
  (802, [1, 0, 2, 3, 5, 4, 6, 9, 7, 8, 10]),
  (804, [1, 2, 0, 3, 5, 4, 6, 9, 7, 8, 10]),
  (1169, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1170, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1172, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree35Wires10_3 : List (ℕ × MaskRewire 11) := [
  (1185, [0, 1, 2, 3, 5, 4, 6, 7, 9, 10, 8]),
  (1186, [1, 0, 2, 3, 5, 4, 6, 7, 9, 10, 8]),
  (1188, [1, 2, 0, 3, 5, 4, 6, 7, 9, 10, 8]),
  (1297, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1298, [1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1300, [1, 2, 0, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1313, [0, 1, 2, 3, 5, 4, 6, 9, 7, 10, 8])]

def fiveTree35Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1314, [1, 0, 2, 3, 5, 4, 6, 9, 7, 10, 8]),
  (1316, [1, 2, 0, 3, 5, 4, 6, 9, 7, 10, 8]),
  (1553, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1554, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1556, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1569, [0, 1, 2, 3, 5, 4, 6, 9, 10, 7, 8]),
  (1570, [1, 0, 2, 3, 5, 4, 6, 9, 10, 7, 8])]

def fiveTree35Wires10_5 : List (ℕ × MaskRewire 11) := [
  (1572, [1, 2, 0, 3, 5, 4, 6, 9, 10, 7, 8])]

def fiveTree35Wires10 : List (ℕ × MaskRewire 11) := fiveTree35Wires10_0 ++ fiveTree35Wires10_1 ++ fiveTree35Wires10_2 ++ fiveTree35Wires10_3 ++ fiveTree35Wires10_4 ++ fiveTree35Wires10_5

def fiveTree35Fix11 : List (ℕ × Bool) := (fiveTree35Wires10.map (fun q => (q.1,false))) ++ fiveTree35Fix10

def fiveTree35Wires11_0 : List (ℕ × MaskRewire 11) := [
  (147, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (149, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (150, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (165, [0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10]),
  (166, [2, 0, 1, 3, 5, 4, 6, 7, 8, 9, 10]),
  (275, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def fiveTree35Wires11_1 : List (ℕ × MaskRewire 11) := [
  (277, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (278, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (291, [0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10]),
  (293, [0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10]),
  (294, [2, 0, 1, 3, 5, 4, 6, 8, 7, 9, 10]),
  (531, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (533, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10])]

def fiveTree35Wires11_2 : List (ℕ × MaskRewire 11) := [
  (534, [2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (547, [0, 1, 2, 3, 5, 4, 6, 8, 9, 7, 10]),
  (549, [0, 2, 1, 3, 5, 4, 6, 8, 9, 7, 10]),
  (550, [2, 0, 1, 3, 5, 4, 6, 8, 9, 7, 10]),
  (1043, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1045, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1046, [2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree35Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1059, [0, 1, 2, 3, 5, 4, 6, 8, 9, 10, 7]),
  (1061, [0, 2, 1, 3, 5, 4, 6, 8, 9, 10, 7]),
  (1062, [2, 0, 1, 3, 5, 4, 6, 8, 9, 10, 7])]

def fiveTree35Wires11 : List (ℕ × MaskRewire 11) := fiveTree35Wires11_0 ++ fiveTree35Wires11_1 ++ fiveTree35Wires11_2 ++ fiveTree35Wires11_3

def fiveTree35Fix12 : List (ℕ × Bool) := (fiveTree35Wires11.map (fun q => (q.1,false))) ++ fiveTree35Fix11

def fiveTree35Fix13 : List (ℕ × Bool) := (147,true) :: fiveTree35Fix11

def fiveTree35Fix14 : List (ℕ × Bool) := (401,true) :: fiveTree35Fix10

def fiveTree35Fix15 : List (ℕ × Bool) := (56,true) :: fiveTree35Fix9

def fiveTree35Fix16 : List (ℕ × Bool) := (7,true) :: fiveTree35Fix8

def fiveTree35Fix17 : List (ℕ × Bool) := (49,true) :: fiveTree35Fix7

def fiveTree35Fix18 : List (ℕ × Bool) := (176,true) :: fiveTree35Fix6

def fiveTree35Fix19 : List (ℕ × Bool) := (896,true) :: fiveTree35Fix5

def fiveTree35Fix20 : List (ℕ × Bool) := (19,true) :: fiveTree35Fix4

def fiveTree35Fix21 : List (ℕ × Bool) := (400,true) :: fiveTree35Fix3

def fiveTree35Fix22 : List (ℕ × Bool) := (131,true) :: fiveTree35Fix2

def fiveTree35Fix23 : List (ℕ × Bool) := (385,true) :: fiveTree35Fix1

def fiveTree35Fix24 : List (ℕ × Bool) := (145,true) :: fiveTree35Fix0

def fiveTree35Wires24_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree35Wires24 : List (ℕ × MaskRewire 11) := fiveTree35Wires24_0

def fiveTree35Fix25 : List (ℕ × Bool) := (fiveTree35Wires24.map (fun q => (q.1,false))) ++ fiveTree35Fix24

def fiveTree35Wires25_0 : List (ℕ × MaskRewire 11) := [
  (274, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (276, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (530, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (532, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1042, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1044, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree35Wires25 : List (ℕ × MaskRewire 11) := fiveTree35Wires25_0

def fiveTree35Fix26 : List (ℕ × Bool) := (fiveTree35Wires25.map (fun q => (q.1,false))) ++ fiveTree35Fix25

def fiveTree35Fix27 : List (ℕ × Bool) := (274,true) :: fiveTree35Fix25

def fiveTree35Fix28 : List (ℕ × Bool) := (259,true) :: fiveTree35Fix24

end UnionClosedBoundary.FiniteMask
