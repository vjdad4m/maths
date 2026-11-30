import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityElevenFiveNoon2Data
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon26Slots : ℕ := fiveNoon2Slots
theorem fiveNoon26Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon26Slots := fiveNoon2Slots_ok

def fiveNoon26Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,true), (2042,false), (2044,true)]

def fiveNoon26Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon26Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon26Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon26Wires0 : List (ℕ × MaskRewire 11) := fiveNoon26Wires0_0 ++ fiveNoon26Wires0_1 ++ fiveNoon26Wires0_2

def fiveNoon26Fix1 : List (ℕ × Bool) := (fiveNoon26Wires0.map (fun q => (q.1,false))) ++ fiveNoon26Fix0

def fiveNoon26Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon26Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon26Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon26Wires1 : List (ℕ × MaskRewire 11) := fiveNoon26Wires1_0 ++ fiveNoon26Wires1_1 ++ fiveNoon26Wires1_2

def fiveNoon26Fix2 : List (ℕ × Bool) := (fiveNoon26Wires1.map (fun q => (q.1,false))) ++ fiveNoon26Fix1

def fiveNoon26Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon26Wires2_1 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon26Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon26Wires2 : List (ℕ × MaskRewire 11) := fiveNoon26Wires2_0 ++ fiveNoon26Wires2_1 ++ fiveNoon26Wires2_2

def fiveNoon26Fix3 : List (ℕ × Bool) := (fiveNoon26Wires2.map (fun q => (q.1,false))) ++ fiveNoon26Fix2

def fiveNoon26Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon26Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon26Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon26Wires3 : List (ℕ × MaskRewire 11) := fiveNoon26Wires3_0 ++ fiveNoon26Wires3_1 ++ fiveNoon26Wires3_2

def fiveNoon26Fix4 : List (ℕ × Bool) := (fiveNoon26Wires3.map (fun q => (q.1,false))) ++ fiveNoon26Fix3

def fiveNoon26Wires4_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon26Wires4_1 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon26Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon26Wires4 : List (ℕ × MaskRewire 11) := fiveNoon26Wires4_0 ++ fiveNoon26Wires4_1 ++ fiveNoon26Wires4_2

def fiveNoon26Fix5 : List (ℕ × Bool) := (fiveNoon26Wires4.map (fun q => (q.1,false))) ++ fiveNoon26Fix4

def fiveNoon26Wires5_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon26Wires5 : List (ℕ × MaskRewire 11) := fiveNoon26Wires5_0

def fiveNoon26Fix6 : List (ℕ × Bool) := (fiveNoon26Wires5.map (fun q => (q.1,false))) ++ fiveNoon26Fix5

def fiveNoon26Wires6_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon26Wires6 : List (ℕ × MaskRewire 11) := fiveNoon26Wires6_0

def fiveNoon26Fix7 : List (ℕ × Bool) := (fiveNoon26Wires6.map (fun q => (q.1,false))) ++ fiveNoon26Fix6

def fiveNoon26Wires7_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon26Wires7 : List (ℕ × MaskRewire 11) := fiveNoon26Wires7_0

def fiveNoon26Fix8 : List (ℕ × Bool) := (fiveNoon26Wires7.map (fun q => (q.1,false))) ++ fiveNoon26Fix7

def fiveNoon26Wires8_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon26Wires8 : List (ℕ × MaskRewire 11) := fiveNoon26Wires8_0

def fiveNoon26Fix9 : List (ℕ × Bool) := (fiveNoon26Wires8.map (fun q => (q.1,false))) ++ fiveNoon26Fix8

def fiveNoon26Wires9_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (524, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1036, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon26Wires9 : List (ℕ × MaskRewire 11) := fiveNoon26Wires9_0

def fiveNoon26Fix10 : List (ℕ × Bool) := (fiveNoon26Wires9.map (fun q => (q.1,false))) ++ fiveNoon26Fix9

def fiveNoon26Wires10_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon26Wires10 : List (ℕ × MaskRewire 11) := fiveNoon26Wires10_0

def fiveNoon26Fix11 : List (ℕ × Bool) := (fiveNoon26Wires10.map (fun q => (q.1,false))) ++ fiveNoon26Fix10

def fiveNoon26Wires11_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon26Wires11 : List (ℕ × MaskRewire 11) := fiveNoon26Wires11_0

def fiveNoon26Fix12 : List (ℕ × Bool) := (fiveNoon26Wires11.map (fun q => (q.1,false))) ++ fiveNoon26Fix11

def fiveNoon26Wires12_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon26Wires12 : List (ℕ × MaskRewire 11) := fiveNoon26Wires12_0

def fiveNoon26Fix13 : List (ℕ × Bool) := (fiveNoon26Wires12.map (fun q => (q.1,false))) ++ fiveNoon26Fix12

def fiveNoon26Wires13_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon26Wires13 : List (ℕ × MaskRewire 11) := fiveNoon26Wires13_0

def fiveNoon26Fix14 : List (ℕ × Bool) := (fiveNoon26Wires13.map (fun q => (q.1,false))) ++ fiveNoon26Fix13

def fiveNoon26Wires14_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon26Wires14_1 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon26Wires14_2 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon26Wires14 : List (ℕ × MaskRewire 11) := fiveNoon26Wires14_0 ++ fiveNoon26Wires14_1 ++ fiveNoon26Wires14_2

def fiveNoon26Fix15 : List (ℕ × Bool) := (fiveNoon26Wires14.map (fun q => (q.1,false))) ++ fiveNoon26Fix14

def fiveNoon26Wires15_0 : List (ℕ × MaskRewire 11) := [
  (233, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (361, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (425, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (457, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (617, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (681, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (713, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon26Wires15_1 : List (ℕ × MaskRewire 11) := [
  (809, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (841, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (905, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1129, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1193, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1225, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1321, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon26Wires15_2 : List (ℕ × MaskRewire 11) := [
  (1353, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1417, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1577, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1609, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1673, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1801, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon26Wires15 : List (ℕ × MaskRewire 11) := fiveNoon26Wires15_0 ++ fiveNoon26Wires15_1 ++ fiveNoon26Wires15_2

def fiveNoon26Fix16 : List (ℕ × Bool) := (fiveNoon26Wires15.map (fun q => (q.1,false))) ++ fiveNoon26Fix15

def fiveNoon26Wires16_0 : List (ℕ × MaskRewire 11) := [
  (236, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (364, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (428, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (460, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (620, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (684, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (716, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon26Wires16_1 : List (ℕ × MaskRewire 11) := [
  (812, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (844, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (908, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1132, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1196, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1228, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1324, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon26Wires16_2 : List (ℕ × MaskRewire 11) := [
  (1356, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1420, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1580, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1612, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1676, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1804, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon26Wires16 : List (ℕ × MaskRewire 11) := fiveNoon26Wires16_0 ++ fiveNoon26Wires16_1 ++ fiveNoon26Wires16_2

def fiveNoon26Fix17 : List (ℕ × Bool) := (fiveNoon26Wires16.map (fun q => (q.1,false))) ++ fiveNoon26Fix16

def fiveNoon26Wires17_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon26Wires17_1 : List (ℕ × MaskRewire 11) := [
  (579, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (643, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (771, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1091, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1155, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1283, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon26Wires17_2 : List (ℕ × MaskRewire 11) := [
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon26Wires17 : List (ℕ × MaskRewire 11) := fiveNoon26Wires17_0 ++ fiveNoon26Wires17_1 ++ fiveNoon26Wires17_2

def fiveNoon26Fix18 : List (ℕ × Bool) := (fiveNoon26Wires17.map (fun q => (q.1,false))) ++ fiveNoon26Fix17

def fiveNoon26Fix19 : List (ℕ × Bool) := (99,true) :: fiveNoon26Fix17

def fiveNoon26Fix20 : List (ℕ × Bool) := (236,true) :: fiveNoon26Fix16

def fiveNoon26Fix21 : List (ℕ × Bool) := (233,true) :: fiveNoon26Fix15

def fiveNoon26Fix22 : List (ℕ × Bool) := (226,true) :: fiveNoon26Fix14

def fiveNoon26Fix23 : List (ℕ × Bool) := (13,true) :: fiveNoon26Fix13

def fiveNoon26Fix24 : List (ℕ × Bool) := (14,true) :: fiveNoon26Fix12

def fiveNoon26Fix25 : List (ℕ × Bool) := (11,true) :: fiveNoon26Fix11

def fiveNoon26Fix26 : List (ℕ × Bool) := (7,true) :: fiveNoon26Fix10

def fiveNoon26Fix27 : List (ℕ × Bool) := (44,true) :: fiveNoon26Fix9

def fiveNoon26Fix28 : List (ℕ × Bool) := (37,true) :: fiveNoon26Fix8

def fiveNoon26Fix29 : List (ℕ × Bool) := (35,true) :: fiveNoon26Fix7

def fiveNoon26Fix30 : List (ℕ × Bool) := (38,true) :: fiveNoon26Fix6

def fiveNoon26Fix31 : List (ℕ × Bool) := (41,true) :: fiveNoon26Fix5

def fiveNoon26Fix32 : List (ℕ × Bool) := (98,true) :: fiveNoon26Fix4

def fiveNoon26Fix33 : List (ℕ × Bool) := (224,true) :: fiveNoon26Fix3

def fiveNoon26Fix34 : List (ℕ × Bool) := (109,true) :: fiveNoon26Fix2

def fiveNoon26Wires34_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon26Wires34_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon26Wires34 : List (ℕ × MaskRewire 11) := fiveNoon26Wires34_0 ++ fiveNoon26Wires34_1

def fiveNoon26Fix35 : List (ℕ × Bool) := (fiveNoon26Wires34.map (fun q => (q.1,false))) ++ fiveNoon26Fix34

def fiveNoon26Wires35_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires35_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon26Wires35 : List (ℕ × MaskRewire 11) := fiveNoon26Wires35_0 ++ fiveNoon26Wires35_1

def fiveNoon26Fix36 : List (ℕ × Bool) := (fiveNoon26Wires35.map (fun q => (q.1,false))) ++ fiveNoon26Fix35

def fiveNoon26Wires36_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (770, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveNoon26Wires36 : List (ℕ × MaskRewire 11) := fiveNoon26Wires36_0

def fiveNoon26Fix37 : List (ℕ × Bool) := (fiveNoon26Wires36.map (fun q => (q.1,false))) ++ fiveNoon26Fix36

def fiveNoon26Wires37_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires37 : List (ℕ × MaskRewire 11) := fiveNoon26Wires37_0

def fiveNoon26Fix38 : List (ℕ × Bool) := (fiveNoon26Wires37.map (fun q => (q.1,false))) ++ fiveNoon26Fix37

def fiveNoon26Wires38_0 : List (ℕ × MaskRewire 11) := [
  (133, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (517, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1029, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires38 : List (ℕ × MaskRewire 11) := fiveNoon26Wires38_0

def fiveNoon26Fix39 : List (ℕ × Bool) := (fiveNoon26Wires38.map (fun q => (q.1,false))) ++ fiveNoon26Fix38

def fiveNoon26Wires39_0 : List (ℕ × MaskRewire 11) := [
  (140, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (524, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1036, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires39 : List (ℕ × MaskRewire 11) := fiveNoon26Wires39_0

def fiveNoon26Fix40 : List (ℕ × Bool) := (fiveNoon26Wires39.map (fun q => (q.1,false))) ++ fiveNoon26Fix39

def fiveNoon26Wires40_0 : List (ℕ × MaskRewire 11) := [
  (137, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (521, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires40 : List (ℕ × MaskRewire 11) := fiveNoon26Wires40_0

def fiveNoon26Fix41 : List (ℕ × Bool) := (fiveNoon26Wires40.map (fun q => (q.1,false))) ++ fiveNoon26Fix40

def fiveNoon26Wires41_0 : List (ℕ × MaskRewire 11) := [
  (134, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (518, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1030, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires41 : List (ℕ × MaskRewire 11) := fiveNoon26Wires41_0

def fiveNoon26Fix42 : List (ℕ × Bool) := (fiveNoon26Wires41.map (fun q => (q.1,false))) ++ fiveNoon26Fix41

def fiveNoon26Wires42_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon26Wires42 : List (ℕ × MaskRewire 11) := fiveNoon26Wires42_0

def fiveNoon26Fix43 : List (ℕ × Bool) := (fiveNoon26Wires42.map (fun q => (q.1,false))) ++ fiveNoon26Fix42

def fiveNoon26Wires43_0 : List (ℕ × MaskRewire 11) := [
  (896, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1792, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9])]

def fiveNoon26Wires43 : List (ℕ × MaskRewire 11) := fiveNoon26Wires43_0

def fiveNoon26Fix44 : List (ℕ × Bool) := (fiveNoon26Wires43.map (fun q => (q.1,false))) ++ fiveNoon26Fix43

def fiveNoon26Fix45 : List (ℕ × Bool) := (896,true) :: fiveNoon26Fix43

def fiveNoon26Fix46 : List (ℕ × Bool) := (224,true) :: fiveNoon26Fix42

def fiveNoon26Fix47 : List (ℕ × Bool) := (134,true) :: fiveNoon26Fix41

def fiveNoon26Fix48 : List (ℕ × Bool) := (137,true) :: fiveNoon26Fix40

def fiveNoon26Fix49 : List (ℕ × Bool) := (140,true) :: fiveNoon26Fix39

def fiveNoon26Fix50 : List (ℕ × Bool) := (133,true) :: fiveNoon26Fix38

def fiveNoon26Fix51 : List (ℕ × Bool) := (131,true) :: fiveNoon26Fix37

def fiveNoon26Fix52 : List (ℕ × Bool) := (386,true) :: fiveNoon26Fix36

def fiveNoon26Fix53 : List (ℕ × Bool) := (162,true) :: fiveNoon26Fix35

def fiveNoon26Fix54 : List (ℕ × Bool) := (416,true) :: fiveNoon26Fix34

def fiveNoon26Fix55 : List (ℕ × Bool) := (225,true) :: fiveNoon26Fix1

def fiveNoon26Wires55_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon26Wires55 : List (ℕ × MaskRewire 11) := fiveNoon26Wires55_0

def fiveNoon26Fix56 : List (ℕ × Bool) := (fiveNoon26Wires55.map (fun q => (q.1,false))) ++ fiveNoon26Fix55

def fiveNoon26Wires56_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon26Wires56_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon26Wires56 : List (ℕ × MaskRewire 11) := fiveNoon26Wires56_0 ++ fiveNoon26Wires56_1

def fiveNoon26Fix57 : List (ℕ × Bool) := (fiveNoon26Wires56.map (fun q => (q.1,false))) ++ fiveNoon26Fix56

def fiveNoon26Wires57_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon26Wires57_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveNoon26Wires57 : List (ℕ × MaskRewire 11) := fiveNoon26Wires57_0 ++ fiveNoon26Wires57_1

def fiveNoon26Fix58 : List (ℕ × Bool) := (fiveNoon26Wires57.map (fun q => (q.1,false))) ++ fiveNoon26Fix57

def fiveNoon26Wires58_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveNoon26Wires58_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveNoon26Wires58 : List (ℕ × MaskRewire 11) := fiveNoon26Wires58_0 ++ fiveNoon26Wires58_1

def fiveNoon26Fix59 : List (ℕ × Bool) := (fiveNoon26Wires58.map (fun q => (q.1,false))) ++ fiveNoon26Fix58

def fiveNoon26Wires59_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveNoon26Wires59 : List (ℕ × MaskRewire 11) := fiveNoon26Wires59_0

def fiveNoon26Fix60 : List (ℕ × Bool) := (fiveNoon26Wires59.map (fun q => (q.1,false))) ++ fiveNoon26Fix59

def fiveNoon26Fix61 : List (ℕ × Bool) := (41,true) :: fiveNoon26Fix59

def fiveNoon26Fix62 : List (ℕ × Bool) := (800,true) :: fiveNoon26Fix58

def fiveNoon26Fix63 : List (ℕ × Bool) := (352,true) :: fiveNoon26Fix57

def fiveNoon26Fix64 : List (ℕ × Bool) := (290,true) :: fiveNoon26Fix56

def fiveNoon26Fix65 : List (ℕ × Bool) := (109,true) :: fiveNoon26Fix55

def fiveNoon26Fix66 : List (ℕ × Bool) := (97,true) :: fiveNoon26Fix0

end UnionClosedBoundary.FiniteMask
