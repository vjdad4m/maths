import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityElevenFiveNoon2Data
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon13Slots : ℕ := fiveNoon2Slots
theorem fiveNoon13Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon13Slots := fiveNoon2Slots_ok

def fiveNoon13Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,true), (2042,false), (2044,false)]

def fiveNoon13Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon13Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon13Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon13Wires0 : List (ℕ × MaskRewire 11) := fiveNoon13Wires0_0 ++ fiveNoon13Wires0_1 ++ fiveNoon13Wires0_2

def fiveNoon13Fix1 : List (ℕ × Bool) := (fiveNoon13Wires0.map (fun q => (q.1,false))) ++ fiveNoon13Fix0

def fiveNoon13Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon13Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon13Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon13Wires1 : List (ℕ × MaskRewire 11) := fiveNoon13Wires1_0 ++ fiveNoon13Wires1_1 ++ fiveNoon13Wires1_2

def fiveNoon13Fix2 : List (ℕ × Bool) := (fiveNoon13Wires1.map (fun q => (q.1,false))) ++ fiveNoon13Fix1

def fiveNoon13Wires2_0 : List (ℕ × MaskRewire 11) := [
  (107, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (171, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (203, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (299, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon13Wires2_1 : List (ℕ × MaskRewire 11) := [
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (331, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (395, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (555, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon13Wires2_2 : List (ℕ × MaskRewire 11) := [
  (587, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (651, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (779, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1067, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon13Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1099, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1163, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1291, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon13Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1547, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon13Wires2 : List (ℕ × MaskRewire 11) := fiveNoon13Wires2_0 ++ fiveNoon13Wires2_1 ++ fiveNoon13Wires2_2 ++ fiveNoon13Wires2_3 ++ fiveNoon13Wires2_4

def fiveNoon13Fix3 : List (ℕ × Bool) := (fiveNoon13Wires2.map (fun q => (q.1,false))) ++ fiveNoon13Fix2

def fiveNoon13Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon13Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon13Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon13Wires3 : List (ℕ × MaskRewire 11) := fiveNoon13Wires3_0 ++ fiveNoon13Wires3_1 ++ fiveNoon13Wires3_2

def fiveNoon13Fix4 : List (ℕ × Bool) := (fiveNoon13Wires3.map (fun q => (q.1,false))) ++ fiveNoon13Fix3

def fiveNoon13Wires4_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveNoon13Wires4_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (517, [0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1029, [0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon13Wires4 : List (ℕ × MaskRewire 11) := fiveNoon13Wires4_0 ++ fiveNoon13Wires4_1

def fiveNoon13Fix5 : List (ℕ × Bool) := (fiveNoon13Wires4.map (fun q => (q.1,false))) ++ fiveNoon13Fix4

def fiveNoon13Wires5_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon13Wires5 : List (ℕ × MaskRewire 11) := fiveNoon13Wires5_0

def fiveNoon13Fix6 : List (ℕ × Bool) := (fiveNoon13Wires5.map (fun q => (q.1,false))) ++ fiveNoon13Fix5

def fiveNoon13Wires6_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon13Wires6 : List (ℕ × MaskRewire 11) := fiveNoon13Wires6_0

def fiveNoon13Fix7 : List (ℕ × Bool) := (fiveNoon13Wires6.map (fun q => (q.1,false))) ++ fiveNoon13Fix6

def fiveNoon13Wires7_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon13Wires7 : List (ℕ × MaskRewire 11) := fiveNoon13Wires7_0

def fiveNoon13Fix8 : List (ℕ × Bool) := (fiveNoon13Wires7.map (fun q => (q.1,false))) ++ fiveNoon13Fix7

def fiveNoon13Fix9 : List (ℕ × Bool) := (11,true) :: fiveNoon13Fix7

def fiveNoon13Fix10 : List (ℕ × Bool) := (41,true) :: fiveNoon13Fix6

def fiveNoon13Fix11 : List (ℕ × Bool) := (38,true) :: fiveNoon13Fix5

def fiveNoon13Fix12 : List (ℕ × Bool) := (35,true) :: fiveNoon13Fix4

def fiveNoon13Fix13 : List (ℕ × Bool) := (224,true) :: fiveNoon13Fix3

def fiveNoon13Fix14 : List (ℕ × Bool) := (109,true) :: fiveNoon13Fix2

def fiveNoon13Fix15 : List (ℕ × Bool) := (225,true) :: fiveNoon13Fix1

def fiveNoon13Fix16 : List (ℕ × Bool) := (97,true) :: fiveNoon13Fix0

end UnionClosedBoundary.FiniteMask
