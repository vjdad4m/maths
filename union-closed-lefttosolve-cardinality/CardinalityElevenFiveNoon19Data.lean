import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityElevenFiveNoon2Data
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon19Slots : ℕ := fiveNoon2Slots
theorem fiveNoon19Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon19Slots := fiveNoon2Slots_ok

def fiveNoon19Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,true), (2044,false)]

def fiveNoon19Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon19Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon19Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon19Wires0 : List (ℕ × MaskRewire 11) := fiveNoon19Wires0_0 ++ fiveNoon19Wires0_1 ++ fiveNoon19Wires0_2

def fiveNoon19Fix1 : List (ℕ × Bool) := (fiveNoon19Wires0.map (fun q => (q.1,false))) ++ fiveNoon19Fix0

def fiveNoon19Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon19Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon19Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon19Wires1 : List (ℕ × MaskRewire 11) := fiveNoon19Wires1_0 ++ fiveNoon19Wires1_1 ++ fiveNoon19Wires1_2

def fiveNoon19Fix2 : List (ℕ × Bool) := (fiveNoon19Wires1.map (fun q => (q.1,false))) ++ fiveNoon19Fix1

def fiveNoon19Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon19Wires2_1 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon19Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon19Wires2 : List (ℕ × MaskRewire 11) := fiveNoon19Wires2_0 ++ fiveNoon19Wires2_1 ++ fiveNoon19Wires2_2

def fiveNoon19Fix3 : List (ℕ × Bool) := (fiveNoon19Wires2.map (fun q => (q.1,false))) ++ fiveNoon19Fix2

def fiveNoon19Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon19Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon19Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon19Wires3 : List (ℕ × MaskRewire 11) := fiveNoon19Wires3_0 ++ fiveNoon19Wires3_1 ++ fiveNoon19Wires3_2

def fiveNoon19Fix4 : List (ℕ × Bool) := (fiveNoon19Wires3.map (fun q => (q.1,false))) ++ fiveNoon19Fix3

def fiveNoon19Wires4_0 : List (ℕ × MaskRewire 11) := [
  (42, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (138, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (266, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (522, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1034, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon19Wires4 : List (ℕ × MaskRewire 11) := fiveNoon19Wires4_0

def fiveNoon19Fix5 : List (ℕ × Bool) := (fiveNoon19Wires4.map (fun q => (q.1,false))) ++ fiveNoon19Fix4

def fiveNoon19Wires5_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon19Wires5 : List (ℕ × MaskRewire 11) := fiveNoon19Wires5_0

def fiveNoon19Fix6 : List (ℕ × Bool) := (fiveNoon19Wires5.map (fun q => (q.1,false))) ++ fiveNoon19Fix5

def fiveNoon19Wires6_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon19Wires6 : List (ℕ × MaskRewire 11) := fiveNoon19Wires6_0

def fiveNoon19Fix7 : List (ℕ × Bool) := (fiveNoon19Wires6.map (fun q => (q.1,false))) ++ fiveNoon19Fix6

def fiveNoon19Wires7_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon19Wires7 : List (ℕ × MaskRewire 11) := fiveNoon19Wires7_0

def fiveNoon19Fix8 : List (ℕ × Bool) := (fiveNoon19Wires7.map (fun q => (q.1,false))) ++ fiveNoon19Fix7

def fiveNoon19Fix9 : List (ℕ × Bool) := (38,true) :: fiveNoon19Fix7

def fiveNoon19Fix10 : List (ℕ × Bool) := (37,true) :: fiveNoon19Fix6

def fiveNoon19Fix11 : List (ℕ × Bool) := (35,true) :: fiveNoon19Fix5

def fiveNoon19Fix12 : List (ℕ × Bool) := (42,true) :: fiveNoon19Fix4

def fiveNoon19Fix13 : List (ℕ × Bool) := (224,true) :: fiveNoon19Fix3

def fiveNoon19Fix14 : List (ℕ × Bool) := (109,true) :: fiveNoon19Fix2

def fiveNoon19Fix15 : List (ℕ × Bool) := (225,true) :: fiveNoon19Fix1

def fiveNoon19Fix16 : List (ℕ × Bool) := (97,true) :: fiveNoon19Fix0

end UnionClosedBoundary.FiniteMask
