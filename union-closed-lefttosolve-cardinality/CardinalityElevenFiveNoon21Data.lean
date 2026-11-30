import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityElevenFiveNoon2Data
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon21Slots : ℕ := fiveNoon2Slots
theorem fiveNoon21Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon21Slots := fiveNoon2Slots_ok

def fiveNoon21Fix0 : List (ℕ × Bool) := [(2032,false), (2033,true), (2034,true), (2035,true), (2036,true), (2037,true), (2038,true), (2040,false), (2041,true), (2042,true), (2044,false)]

def fiveNoon21Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon21Wires0_1 : List (ℕ × MaskRewire 11) := [
  (290, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (322, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (546, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon21Wires0_2 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (578, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (642, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (770, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon21Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1058, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1090, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1154, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1282, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon21Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1538, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon21Wires0 : List (ℕ × MaskRewire 11) := fiveNoon21Wires0_0 ++ fiveNoon21Wires0_1 ++ fiveNoon21Wires0_2 ++ fiveNoon21Wires0_3 ++ fiveNoon21Wires0_4

def fiveNoon21Fix1 : List (ℕ × Bool) := (fiveNoon21Wires0.map (fun q => (q.1,false))) ++ fiveNoon21Fix0

def fiveNoon21Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (226, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (354, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (418, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveNoon21Wires1_1 : List (ℕ × MaskRewire 11) := [
  (450, [1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (610, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (674, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (706, [1, 0, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon21Wires1_2 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (802, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (834, [1, 0, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (898, [1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires1_3 : List (ℕ × MaskRewire 11) := [
  (1122, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1186, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1218, [1, 0, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1314, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon21Wires1_4 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1346, [1, 0, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1410, [1, 0, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1570, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveNoon21Wires1_5 : List (ℕ × MaskRewire 11) := [
  (1602, [1, 0, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1666, [1, 0, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1794, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon21Wires1 : List (ℕ × MaskRewire 11) := fiveNoon21Wires1_0 ++ fiveNoon21Wires1_1 ++ fiveNoon21Wires1_2 ++ fiveNoon21Wires1_3 ++ fiveNoon21Wires1_4 ++ fiveNoon21Wires1_5

def fiveNoon21Fix2 : List (ℕ × Bool) := (fiveNoon21Wires1.map (fun q => (q.1,false))) ++ fiveNoon21Fix1

def fiveNoon21Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (110, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (174, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (206, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon21Wires2_1 : List (ℕ × MaskRewire 11) := [
  (302, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (334, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (398, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (558, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon21Wires2_2 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (590, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (654, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (782, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon21Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1070, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1102, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1166, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1294, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon21Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1550, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon21Wires2 : List (ℕ × MaskRewire 11) := fiveNoon21Wires2_0 ++ fiveNoon21Wires2_1 ++ fiveNoon21Wires2_2 ++ fiveNoon21Wires2_3 ++ fiveNoon21Wires2_4

def fiveNoon21Fix3 : List (ℕ × Bool) := (fiveNoon21Wires2.map (fun q => (q.1,false))) ++ fiveNoon21Fix2

def fiveNoon21Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon21Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon21Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon21Wires3 : List (ℕ × MaskRewire 11) := fiveNoon21Wires3_0 ++ fiveNoon21Wires3_1 ++ fiveNoon21Wires3_2

def fiveNoon21Fix4 : List (ℕ × Bool) := (fiveNoon21Wires3.map (fun q => (q.1,false))) ++ fiveNoon21Fix3

def fiveNoon21Wires4_0 : List (ℕ × MaskRewire 11) := [
  (100, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (324, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (388, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon21Wires4_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (644, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (772, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1092, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1156, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1284, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon21Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1540, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon21Wires4 : List (ℕ × MaskRewire 11) := fiveNoon21Wires4_0 ++ fiveNoon21Wires4_1 ++ fiveNoon21Wires4_2

def fiveNoon21Fix5 : List (ℕ × Bool) := (fiveNoon21Wires4.map (fun q => (q.1,false))) ++ fiveNoon21Fix4

def fiveNoon21Wires5_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (134, [1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveNoon21Wires5_1 : List (ℕ × MaskRewire 11) := [
  (262, [1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (518, [1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1030, [1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon21Wires5 : List (ℕ × MaskRewire 11) := fiveNoon21Wires5_0 ++ fiveNoon21Wires5_1

def fiveNoon21Fix6 : List (ℕ × Bool) := (fiveNoon21Wires5.map (fun q => (q.1,false))) ++ fiveNoon21Fix5

def fiveNoon21Wires6_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (74, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (138, [1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveNoon21Wires6_1 : List (ℕ × MaskRewire 11) := [
  (266, [1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (522, [1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1034, [1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon21Wires6 : List (ℕ × MaskRewire 11) := fiveNoon21Wires6_0 ++ fiveNoon21Wires6_1

def fiveNoon21Fix7 : List (ℕ × Bool) := (fiveNoon21Wires6.map (fun q => (q.1,false))) ++ fiveNoon21Fix6

def fiveNoon21Wires7_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon21Wires7 : List (ℕ × MaskRewire 11) := fiveNoon21Wires7_0

def fiveNoon21Fix8 : List (ℕ × Bool) := (fiveNoon21Wires7.map (fun q => (q.1,false))) ++ fiveNoon21Fix7

def fiveNoon21Wires8_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon21Wires8 : List (ℕ × MaskRewire 11) := fiveNoon21Wires8_0

def fiveNoon21Fix9 : List (ℕ × Bool) := (fiveNoon21Wires8.map (fun q => (q.1,false))) ++ fiveNoon21Fix8

def fiveNoon21Wires9_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon21Wires9 : List (ℕ × MaskRewire 11) := fiveNoon21Wires9_0

def fiveNoon21Fix10 : List (ℕ × Bool) := (fiveNoon21Wires9.map (fun q => (q.1,false))) ++ fiveNoon21Fix9

def fiveNoon21Wires10_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon21Wires10 : List (ℕ × MaskRewire 11) := fiveNoon21Wires10_0

def fiveNoon21Fix11 : List (ℕ × Bool) := (fiveNoon21Wires10.map (fun q => (q.1,false))) ++ fiveNoon21Fix10

def fiveNoon21Wires11_0 : List (ℕ × MaskRewire 11) := [
  (233, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (234, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (361, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (362, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (425, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (426, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (457, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveNoon21Wires11_1 : List (ℕ × MaskRewire 11) := [
  (458, [1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (617, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (618, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (681, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (682, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (713, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (714, [1, 0, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon21Wires11_2 : List (ℕ × MaskRewire 11) := [
  (809, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (810, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (841, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (842, [1, 0, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (905, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (906, [1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1129, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1130, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1193, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1194, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1225, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1226, [1, 0, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1321, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1322, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon21Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1353, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1354, [1, 0, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1417, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1418, [1, 0, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1577, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1578, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1609, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveNoon21Wires11_5 : List (ℕ × MaskRewire 11) := [
  (1610, [1, 0, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1673, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1674, [1, 0, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1801, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1802, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon21Wires11 : List (ℕ × MaskRewire 11) := fiveNoon21Wires11_0 ++ fiveNoon21Wires11_1 ++ fiveNoon21Wires11_2 ++ fiveNoon21Wires11_3 ++ fiveNoon21Wires11_4 ++ fiveNoon21Wires11_5

def fiveNoon21Fix12 : List (ℕ × Bool) := (fiveNoon21Wires11.map (fun q => (q.1,false))) ++ fiveNoon21Fix11

def fiveNoon21Wires12_0 : List (ℕ × MaskRewire 11) := [
  (101, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (102, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (165, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (166, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (197, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (198, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (293, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon21Wires12_1 : List (ℕ × MaskRewire 11) := [
  (294, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (325, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (326, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (389, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (390, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (549, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (550, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon21Wires12_2 : List (ℕ × MaskRewire 11) := [
  (581, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (582, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (645, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (646, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (773, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (774, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1061, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon21Wires12_3 : List (ℕ × MaskRewire 11) := [
  (1062, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1093, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1094, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1157, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1158, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1285, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1286, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon21Wires12_4 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1542, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon21Wires12 : List (ℕ × MaskRewire 11) := fiveNoon21Wires12_0 ++ fiveNoon21Wires12_1 ++ fiveNoon21Wires12_2 ++ fiveNoon21Wires12_3 ++ fiveNoon21Wires12_4

def fiveNoon21Fix13 : List (ℕ × Bool) := (fiveNoon21Wires12.map (fun q => (q.1,false))) ++ fiveNoon21Fix12

def fiveNoon21Fix14 : List (ℕ × Bool) := (101,true) :: fiveNoon21Fix12

def fiveNoon21Fix15 : List (ℕ × Bool) := (233,true) :: fiveNoon21Fix11

def fiveNoon21Fix16 : List (ℕ × Bool) := (7,true) :: fiveNoon21Fix10

def fiveNoon21Fix17 : List (ℕ × Bool) := (11,true) :: fiveNoon21Fix9

def fiveNoon21Fix18 : List (ℕ × Bool) := (13,true) :: fiveNoon21Fix8

def fiveNoon21Fix19 : List (ℕ × Bool) := (35,true) :: fiveNoon21Fix7

def fiveNoon21Fix20 : List (ℕ × Bool) := (41,true) :: fiveNoon21Fix6

def fiveNoon21Fix21 : List (ℕ × Bool) := (37,true) :: fiveNoon21Fix5

def fiveNoon21Fix22 : List (ℕ × Bool) := (100,true) :: fiveNoon21Fix4

def fiveNoon21Fix23 : List (ℕ × Bool) := (224,true) :: fiveNoon21Fix3

def fiveNoon21Fix24 : List (ℕ × Bool) := (109,true) :: fiveNoon21Fix2

def fiveNoon21Wires24_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon21Wires24_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon21Wires24 : List (ℕ × MaskRewire 11) := fiveNoon21Wires24_0 ++ fiveNoon21Wires24_1

def fiveNoon21Fix25 : List (ℕ × Bool) := (fiveNoon21Wires24.map (fun q => (q.1,false))) ++ fiveNoon21Fix24

def fiveNoon21Wires25_0 : List (ℕ × MaskRewire 11) := [
  (164, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires25_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon21Wires25 : List (ℕ × MaskRewire 11) := fiveNoon21Wires25_0 ++ fiveNoon21Wires25_1

def fiveNoon21Fix26 : List (ℕ × Bool) := (fiveNoon21Wires25.map (fun q => (q.1,false))) ++ fiveNoon21Fix25

def fiveNoon21Wires26_0 : List (ℕ × MaskRewire 11) := [
  (388, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (772, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1156, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1284, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1540, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveNoon21Wires26 : List (ℕ × MaskRewire 11) := fiveNoon21Wires26_0

def fiveNoon21Fix27 : List (ℕ × Bool) := (fiveNoon21Wires26.map (fun q => (q.1,false))) ++ fiveNoon21Fix26

def fiveNoon21Wires27_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires27 : List (ℕ × MaskRewire 11) := fiveNoon21Wires27_0

def fiveNoon21Fix28 : List (ℕ × Bool) := (fiveNoon21Wires27.map (fun q => (q.1,false))) ++ fiveNoon21Fix27

def fiveNoon21Wires28_0 : List (ℕ × MaskRewire 11) := [
  (133, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (517, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1029, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires28 : List (ℕ × MaskRewire 11) := fiveNoon21Wires28_0

def fiveNoon21Fix29 : List (ℕ × Bool) := (fiveNoon21Wires28.map (fun q => (q.1,false))) ++ fiveNoon21Fix28

def fiveNoon21Wires29_0 : List (ℕ × MaskRewire 11) := [
  (134, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (518, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1030, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires29 : List (ℕ × MaskRewire 11) := fiveNoon21Wires29_0

def fiveNoon21Fix30 : List (ℕ × Bool) := (fiveNoon21Wires29.map (fun q => (q.1,false))) ++ fiveNoon21Fix29

def fiveNoon21Wires30_0 : List (ℕ × MaskRewire 11) := [
  (137, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (521, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires30 : List (ℕ × MaskRewire 11) := fiveNoon21Wires30_0

def fiveNoon21Fix31 : List (ℕ × Bool) := (fiveNoon21Wires30.map (fun q => (q.1,false))) ++ fiveNoon21Fix30

def fiveNoon21Wires31_0 : List (ℕ × MaskRewire 11) := [
  (138, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (266, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (522, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1034, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires31 : List (ℕ × MaskRewire 11) := fiveNoon21Wires31_0

def fiveNoon21Fix32 : List (ℕ × Bool) := (fiveNoon21Wires31.map (fun q => (q.1,false))) ++ fiveNoon21Fix31

def fiveNoon21Wires32_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon21Wires32 : List (ℕ × MaskRewire 11) := fiveNoon21Wires32_0

def fiveNoon21Fix33 : List (ℕ × Bool) := (fiveNoon21Wires32.map (fun q => (q.1,false))) ++ fiveNoon21Fix32

def fiveNoon21Wires33_0 : List (ℕ × MaskRewire 11) := [
  (896, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1408, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1792, [0, 1, 2, 3, 4, 5, 6, 10, 7, 8, 9])]

def fiveNoon21Wires33 : List (ℕ × MaskRewire 11) := fiveNoon21Wires33_0

def fiveNoon21Fix34 : List (ℕ × Bool) := (fiveNoon21Wires33.map (fun q => (q.1,false))) ++ fiveNoon21Fix33

def fiveNoon21Wires34_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveNoon21Wires34 : List (ℕ × MaskRewire 11) := fiveNoon21Wires34_0

def fiveNoon21Fix35 : List (ℕ × Bool) := (fiveNoon21Wires34.map (fun q => (q.1,false))) ++ fiveNoon21Fix34

def fiveNoon21Wires35_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveNoon21Wires35 : List (ℕ × MaskRewire 11) := fiveNoon21Wires35_0

def fiveNoon21Fix36 : List (ℕ × Bool) := (fiveNoon21Wires35.map (fun q => (q.1,false))) ++ fiveNoon21Fix35

def fiveNoon21Wires36_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveNoon21Wires36 : List (ℕ × MaskRewire 11) := fiveNoon21Wires36_0

def fiveNoon21Fix37 : List (ℕ × Bool) := (fiveNoon21Wires36.map (fun q => (q.1,false))) ++ fiveNoon21Fix36

def fiveNoon21Fix38 : List (ℕ × Bool) := (37,true) :: fiveNoon21Fix36

def fiveNoon21Fix39 : List (ℕ × Bool) := (35,true) :: fiveNoon21Fix35

def fiveNoon21Fix40 : List (ℕ × Bool) := (41,true) :: fiveNoon21Fix34

def fiveNoon21Fix41 : List (ℕ × Bool) := (896,true) :: fiveNoon21Fix33

def fiveNoon21Fix42 : List (ℕ × Bool) := (224,true) :: fiveNoon21Fix32

def fiveNoon21Fix43 : List (ℕ × Bool) := (138,true) :: fiveNoon21Fix31

def fiveNoon21Fix44 : List (ℕ × Bool) := (137,true) :: fiveNoon21Fix30

def fiveNoon21Fix45 : List (ℕ × Bool) := (134,true) :: fiveNoon21Fix29

def fiveNoon21Fix46 : List (ℕ × Bool) := (133,true) :: fiveNoon21Fix28

def fiveNoon21Fix47 : List (ℕ × Bool) := (131,true) :: fiveNoon21Fix27

def fiveNoon21Fix48 : List (ℕ × Bool) := (388,true) :: fiveNoon21Fix26

def fiveNoon21Fix49 : List (ℕ × Bool) := (164,true) :: fiveNoon21Fix25

def fiveNoon21Fix50 : List (ℕ × Bool) := (416,true) :: fiveNoon21Fix24

def fiveNoon21Fix51 : List (ℕ × Bool) := (225,true) :: fiveNoon21Fix1

def fiveNoon21Wires51_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon21Wires51 : List (ℕ × MaskRewire 11) := fiveNoon21Wires51_0

def fiveNoon21Fix52 : List (ℕ × Bool) := (fiveNoon21Wires51.map (fun q => (q.1,false))) ++ fiveNoon21Fix51

def fiveNoon21Wires52_0 : List (ℕ × MaskRewire 11) := [
  (292, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (388, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (644, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon21Wires52_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1156, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon21Wires52 : List (ℕ × MaskRewire 11) := fiveNoon21Wires52_0 ++ fiveNoon21Wires52_1

def fiveNoon21Fix53 : List (ℕ × Bool) := (fiveNoon21Wires52.map (fun q => (q.1,false))) ++ fiveNoon21Fix52

def fiveNoon21Wires53_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon21Wires53_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveNoon21Wires53 : List (ℕ × MaskRewire 11) := fiveNoon21Wires53_0 ++ fiveNoon21Wires53_1

def fiveNoon21Fix54 : List (ℕ × Bool) := (fiveNoon21Wires53.map (fun q => (q.1,false))) ++ fiveNoon21Fix53

def fiveNoon21Wires54_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveNoon21Wires54_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveNoon21Wires54 : List (ℕ × MaskRewire 11) := fiveNoon21Wires54_0 ++ fiveNoon21Wires54_1

def fiveNoon21Fix55 : List (ℕ × Bool) := (fiveNoon21Wires54.map (fun q => (q.1,false))) ++ fiveNoon21Fix54

def fiveNoon21Fix56 : List (ℕ × Bool) := (800,true) :: fiveNoon21Fix54

def fiveNoon21Fix57 : List (ℕ × Bool) := (352,true) :: fiveNoon21Fix53

def fiveNoon21Fix58 : List (ℕ × Bool) := (292,true) :: fiveNoon21Fix52

def fiveNoon21Fix59 : List (ℕ × Bool) := (109,true) :: fiveNoon21Fix51

def fiveNoon21Fix60 : List (ℕ × Bool) := (97,true) :: fiveNoon21Fix0

end UnionClosedBoundary.FiniteMask
