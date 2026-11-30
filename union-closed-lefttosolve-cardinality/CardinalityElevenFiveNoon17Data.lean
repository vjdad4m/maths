import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityElevenFiveNoon2Data
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon17Slots : ℕ := fiveNoon2Slots
theorem fiveNoon17Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon17Slots := fiveNoon2Slots_ok

def fiveNoon17Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,true), (2037,true), (2038,true), (2040,false), (2041,true), (2042,false), (2044,false)]

def fiveNoon17Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon17Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon17Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon17Wires0 : List (ℕ × MaskRewire 11) := fiveNoon17Wires0_0 ++ fiveNoon17Wires0_1 ++ fiveNoon17Wires0_2

def fiveNoon17Fix1 : List (ℕ × Bool) := (fiveNoon17Wires0.map (fun q => (q.1,false))) ++ fiveNoon17Fix0

def fiveNoon17Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon17Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon17Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon17Wires1 : List (ℕ × MaskRewire 11) := fiveNoon17Wires1_0 ++ fiveNoon17Wires1_1 ++ fiveNoon17Wires1_2

def fiveNoon17Fix2 : List (ℕ × Bool) := (fiveNoon17Wires1.map (fun q => (q.1,false))) ++ fiveNoon17Fix1

def fiveNoon17Wires2_0 : List (ℕ × MaskRewire 11) := [
  (107, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (171, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (203, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (299, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon17Wires2_1 : List (ℕ × MaskRewire 11) := [
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (331, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (395, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (555, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon17Wires2_2 : List (ℕ × MaskRewire 11) := [
  (587, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (651, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (779, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1067, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon17Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1099, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1163, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1291, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon17Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1547, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon17Wires2 : List (ℕ × MaskRewire 11) := fiveNoon17Wires2_0 ++ fiveNoon17Wires2_1 ++ fiveNoon17Wires2_2 ++ fiveNoon17Wires2_3 ++ fiveNoon17Wires2_4

def fiveNoon17Fix3 : List (ℕ × Bool) := (fiveNoon17Wires2.map (fun q => (q.1,false))) ++ fiveNoon17Fix2

def fiveNoon17Wires3_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon17Wires3_1 : List (ℕ × MaskRewire 11) := [
  (292, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (324, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (388, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (548, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon17Wires3_2 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (580, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (644, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (772, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon17Wires3_3 : List (ℕ × MaskRewire 11) := [
  (1060, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1092, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1156, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1284, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon17Wires3_4 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1540, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon17Wires3 : List (ℕ × MaskRewire 11) := fiveNoon17Wires3_0 ++ fiveNoon17Wires3_1 ++ fiveNoon17Wires3_2 ++ fiveNoon17Wires3_3 ++ fiveNoon17Wires3_4

def fiveNoon17Fix4 : List (ℕ × Bool) := (fiveNoon17Wires3.map (fun q => (q.1,false))) ++ fiveNoon17Fix3

def fiveNoon17Wires4_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon17Wires4_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon17Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon17Wires4 : List (ℕ × MaskRewire 11) := fiveNoon17Wires4_0 ++ fiveNoon17Wires4_1 ++ fiveNoon17Wires4_2

def fiveNoon17Fix5 : List (ℕ × Bool) := (fiveNoon17Wires4.map (fun q => (q.1,false))) ++ fiveNoon17Fix4

def fiveNoon17Wires5_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveNoon17Wires5_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (517, [0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1029, [0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon17Wires5 : List (ℕ × MaskRewire 11) := fiveNoon17Wires5_0 ++ fiveNoon17Wires5_1

def fiveNoon17Fix6 : List (ℕ × Bool) := (fiveNoon17Wires5.map (fun q => (q.1,false))) ++ fiveNoon17Fix5

def fiveNoon17Wires6_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon17Wires6 : List (ℕ × MaskRewire 11) := fiveNoon17Wires6_0

def fiveNoon17Fix7 : List (ℕ × Bool) := (fiveNoon17Wires6.map (fun q => (q.1,false))) ++ fiveNoon17Fix6

def fiveNoon17Wires7_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon17Wires7 : List (ℕ × MaskRewire 11) := fiveNoon17Wires7_0

def fiveNoon17Fix8 : List (ℕ × Bool) := (fiveNoon17Wires7.map (fun q => (q.1,false))) ++ fiveNoon17Fix7

def fiveNoon17Wires8_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon17Wires8 : List (ℕ × MaskRewire 11) := fiveNoon17Wires8_0

def fiveNoon17Fix9 : List (ℕ × Bool) := (fiveNoon17Wires8.map (fun q => (q.1,false))) ++ fiveNoon17Fix8

def fiveNoon17Wires9_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon17Wires9 : List (ℕ × MaskRewire 11) := fiveNoon17Wires9_0

def fiveNoon17Fix10 : List (ℕ × Bool) := (fiveNoon17Wires9.map (fun q => (q.1,false))) ++ fiveNoon17Fix9

def fiveNoon17Wires10_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon17Wires10 : List (ℕ × MaskRewire 11) := fiveNoon17Wires10_0

def fiveNoon17Fix11 : List (ℕ × Bool) := (fiveNoon17Wires10.map (fun q => (q.1,false))) ++ fiveNoon17Fix10

def fiveNoon17Wires11_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (228, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (356, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (420, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveNoon17Wires11_1 : List (ℕ × MaskRewire 11) := [
  (452, [0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (612, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (676, [0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (708, [0, 2, 1, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon17Wires11_2 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (804, [0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (836, [0, 2, 1, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (900, [0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon17Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1124, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1188, [0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1220, [0, 2, 1, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1316, [0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon17Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1348, [0, 2, 1, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1412, [0, 2, 1, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1572, [0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveNoon17Wires11_5 : List (ℕ × MaskRewire 11) := [
  (1604, [0, 2, 1, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1668, [0, 2, 1, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1796, [0, 2, 1, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon17Wires11 : List (ℕ × MaskRewire 11) := fiveNoon17Wires11_0 ++ fiveNoon17Wires11_1 ++ fiveNoon17Wires11_2 ++ fiveNoon17Wires11_3 ++ fiveNoon17Wires11_4 ++ fiveNoon17Wires11_5

def fiveNoon17Fix12 : List (ℕ × Bool) := (fiveNoon17Wires11.map (fun q => (q.1,false))) ++ fiveNoon17Fix11

def fiveNoon17Fix13 : List (ℕ × Bool) := (226,true) :: fiveNoon17Fix11

def fiveNoon17Fix14 : List (ℕ × Bool) := (14,true) :: fiveNoon17Fix10

def fiveNoon17Fix15 : List (ℕ × Bool) := (7,true) :: fiveNoon17Fix9

def fiveNoon17Fix16 : List (ℕ × Bool) := (11,true) :: fiveNoon17Fix8

def fiveNoon17Fix17 : List (ℕ × Bool) := (41,true) :: fiveNoon17Fix7

def fiveNoon17Fix18 : List (ℕ × Bool) := (38,true) :: fiveNoon17Fix6

def fiveNoon17Fix19 : List (ℕ × Bool) := (35,true) :: fiveNoon17Fix5

def fiveNoon17Fix20 : List (ℕ × Bool) := (224,true) :: fiveNoon17Fix4

def fiveNoon17Fix21 : List (ℕ × Bool) := (98,true) :: fiveNoon17Fix3

def fiveNoon17Fix22 : List (ℕ × Bool) := (109,true) :: fiveNoon17Fix2

def fiveNoon17Wires22_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon17Wires22_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon17Wires22 : List (ℕ × MaskRewire 11) := fiveNoon17Wires22_0 ++ fiveNoon17Wires22_1

def fiveNoon17Fix23 : List (ℕ × Bool) := (fiveNoon17Wires22.map (fun q => (q.1,false))) ++ fiveNoon17Fix22

def fiveNoon17Wires23_0 : List (ℕ × MaskRewire 11) := [
  (164, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon17Wires23_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon17Wires23 : List (ℕ × MaskRewire 11) := fiveNoon17Wires23_0 ++ fiveNoon17Wires23_1

def fiveNoon17Fix24 : List (ℕ × Bool) := (fiveNoon17Wires23.map (fun q => (q.1,false))) ++ fiveNoon17Fix23

def fiveNoon17Wires24_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon17Wires24_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon17Wires24 : List (ℕ × MaskRewire 11) := fiveNoon17Wires24_0 ++ fiveNoon17Wires24_1

def fiveNoon17Fix25 : List (ℕ × Bool) := (fiveNoon17Wires24.map (fun q => (q.1,false))) ++ fiveNoon17Fix24

def fiveNoon17Wires25_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (770, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveNoon17Wires25 : List (ℕ × MaskRewire 11) := fiveNoon17Wires25_0

def fiveNoon17Fix26 : List (ℕ × Bool) := (fiveNoon17Wires25.map (fun q => (q.1,false))) ++ fiveNoon17Fix25

def fiveNoon17Wires26_0 : List (ℕ × MaskRewire 11) := [
  (388, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (772, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1156, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1284, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1540, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveNoon17Wires26 : List (ℕ × MaskRewire 11) := fiveNoon17Wires26_0

def fiveNoon17Fix27 : List (ℕ × Bool) := (fiveNoon17Wires26.map (fun q => (q.1,false))) ++ fiveNoon17Fix26

def fiveNoon17Wires27_0 : List (ℕ × MaskRewire 11) := [
  (134, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (518, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1030, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon17Wires27 : List (ℕ × MaskRewire 11) := fiveNoon17Wires27_0

def fiveNoon17Fix28 : List (ℕ × Bool) := (fiveNoon17Wires27.map (fun q => (q.1,false))) ++ fiveNoon17Fix27

def fiveNoon17Wires28_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon17Wires28 : List (ℕ × MaskRewire 11) := fiveNoon17Wires28_0

def fiveNoon17Fix29 : List (ℕ × Bool) := (fiveNoon17Wires28.map (fun q => (q.1,false))) ++ fiveNoon17Fix28

def fiveNoon17Fix30 : List (ℕ × Bool) := (131,true) :: fiveNoon17Fix28

def fiveNoon17Fix31 : List (ℕ × Bool) := (134,true) :: fiveNoon17Fix27

def fiveNoon17Fix32 : List (ℕ × Bool) := (388,true) :: fiveNoon17Fix26

def fiveNoon17Fix33 : List (ℕ × Bool) := (386,true) :: fiveNoon17Fix25

def fiveNoon17Fix34 : List (ℕ × Bool) := (162,true) :: fiveNoon17Fix24

def fiveNoon17Fix35 : List (ℕ × Bool) := (164,true) :: fiveNoon17Fix23

def fiveNoon17Fix36 : List (ℕ × Bool) := (416,true) :: fiveNoon17Fix22

def fiveNoon17Fix37 : List (ℕ × Bool) := (225,true) :: fiveNoon17Fix1

def fiveNoon17Wires37_0 : List (ℕ × MaskRewire 11) := [
  (107, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (171, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (203, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon17Wires37 : List (ℕ × MaskRewire 11) := fiveNoon17Wires37_0

def fiveNoon17Fix38 : List (ℕ × Bool) := (fiveNoon17Wires37.map (fun q => (q.1,false))) ++ fiveNoon17Fix37

def fiveNoon17Wires38_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveNoon17Wires38_1 : List (ℕ × MaskRewire 11) := [
  (548, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (580, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (644, [0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon17Wires38_2 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8]),
  (1156, [0, 2, 1, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon17Wires38 : List (ℕ × MaskRewire 11) := fiveNoon17Wires38_0 ++ fiveNoon17Wires38_1 ++ fiveNoon17Wires38_2

def fiveNoon17Fix39 : List (ℕ × Bool) := (fiveNoon17Wires38.map (fun q => (q.1,false))) ++ fiveNoon17Fix38

def fiveNoon17Fix40 : List (ℕ × Bool) := (290,true) :: fiveNoon17Fix38

def fiveNoon17Fix41 : List (ℕ × Bool) := (109,true) :: fiveNoon17Fix37

def fiveNoon17Fix42 : List (ℕ × Bool) := (97,true) :: fiveNoon17Fix0

end UnionClosedBoundary.FiniteMask
