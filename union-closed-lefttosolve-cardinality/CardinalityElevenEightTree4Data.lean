import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree4Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (1,2)]

def eightTree4Slots : ℕ := 32317006071311007300714876688669951960349131524534694890730023959925192560470891633547738984204687512640346090706856269596672692841313639289684594570972819838765922202137153311200948188701739152374875565157669794419968894321198839964771960501972501595914643462105291748314036522790664211940021897301105764113948218377344698594547100146245659086043188209251089498595775945072982985582118045471348333120769688489295628813218395752796510532162695861514427207721840450190222450441096518925333131211736207973527594388044104602704527353705103787163121350851377719925000641325209697741409866380733859460384929110996619421825
theorem eightTree4Slots_ok : binaryLPSlots 11 eightTree4Shape eightTree4Slots := by decide +kernel

def eightTree4Fix0 : List (ℕ × Bool) := []

def eightTree4Wires0_0 : List (ℕ × MaskRewire 11) := [
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (529, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires0_1 : List (ℕ × MaskRewire 11) := [
  (530, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (532, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (536, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (545, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (546, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (548, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (552, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def eightTree4Wires0_2 : List (ℕ × MaskRewire 11) := [
  (560, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 8, 10, 9]),
  (1057, [0, 2, 3, 4, 5, 1, 6, 7, 8, 10, 9]),
  (1058, [2, 0, 3, 4, 5, 1, 6, 7, 8, 10, 9]),
  (1060, [2, 3, 0, 4, 5, 1, 6, 7, 8, 10, 9])]

def eightTree4Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1064, [2, 3, 4, 0, 5, 1, 6, 7, 8, 10, 9]),
  (1072, [2, 3, 4, 5, 0, 1, 6, 7, 8, 10, 9])]

def eightTree4Wires0 : List (ℕ × MaskRewire 11) := eightTree4Wires0_0 ++ eightTree4Wires0_1 ++ eightTree4Wires0_2 ++ eightTree4Wires0_3 ++ eightTree4Wires0_4

def eightTree4Fix1 : List (ℕ × Bool) := (eightTree4Wires0.map (fun q => (q.1,false))) ++ eightTree4Fix0

def eightTree4Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def eightTree4Wires1_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def eightTree4Wires1 : List (ℕ × MaskRewire 11) := eightTree4Wires1_0 ++ eightTree4Wires1_1 ++ eightTree4Wires1_2

def eightTree4Fix2 : List (ℕ × Bool) := (eightTree4Wires1.map (fun q => (q.1,false))) ++ eightTree4Fix1

def eightTree4Wires2_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires2_1 : List (ℕ × MaskRewire 11) := [
  (146, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (161, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (162, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (164, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (168, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def eightTree4Wires2_2 : List (ℕ × MaskRewire 11) := [
  (176, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10])]

def eightTree4Wires2 : List (ℕ × MaskRewire 11) := eightTree4Wires2_0 ++ eightTree4Wires2_1 ++ eightTree4Wires2_2

def eightTree4Fix3 : List (ℕ × Bool) := (eightTree4Wires2.map (fun q => (q.1,false))) ++ eightTree4Fix2

def eightTree4Wires3_0 : List (ℕ × MaskRewire 11) := [
  (641, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (648, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (656, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (672, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10]),
  (1153, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires3_1 : List (ℕ × MaskRewire 11) := [
  (1154, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1156, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1160, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1168, [1, 2, 3, 4, 0, 5, 6, 7, 8, 10, 9]),
  (1184, [1, 2, 3, 4, 5, 0, 6, 7, 8, 10, 9])]

def eightTree4Wires3 : List (ℕ × MaskRewire 11) := eightTree4Wires3_0 ++ eightTree4Wires3_1

def eightTree4Fix4 : List (ℕ × Bool) := (eightTree4Wires3.map (fun q => (q.1,false))) ++ eightTree4Fix3

def eightTree4Wires4_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (208, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (224, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def eightTree4Wires4 : List (ℕ × MaskRewire 11) := eightTree4Wires4_0

def eightTree4Fix5 : List (ℕ × Bool) := (eightTree4Wires4.map (fun q => (q.1,false))) ++ eightTree4Fix4

def eightTree4Wires5_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (1568, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def eightTree4Wires5 : List (ℕ × MaskRewire 11) := eightTree4Wires5_0

def eightTree4Fix6 : List (ℕ × Bool) := (eightTree4Wires5.map (fun q => (q.1,false))) ++ eightTree4Fix5

def eightTree4Wires6_0 : List (ℕ × MaskRewire 11) := [
  (704, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1216, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires6 : List (ℕ × MaskRewire 11) := eightTree4Wires6_0

def eightTree4Fix7 : List (ℕ × Bool) := (eightTree4Wires6.map (fun q => (q.1,false))) ++ eightTree4Fix6

def eightTree4Wires7_0 : List (ℕ × MaskRewire 11) := [
  (1664, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires7 : List (ℕ × MaskRewire 11) := eightTree4Wires7_0

def eightTree4Fix8 : List (ℕ × Bool) := (eightTree4Wires7.map (fun q => (q.1,false))) ++ eightTree4Fix7

def eightTree4Wires8_0 : List (ℕ × MaskRewire 11) := [
  (1792, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires8 : List (ℕ × MaskRewire 11) := eightTree4Wires8_0

def eightTree4Fix9 : List (ℕ × Bool) := (eightTree4Wires8.map (fun q => (q.1,false))) ++ eightTree4Fix8

def eightTree4Wires9_0 : List (ℕ × MaskRewire 11) := [
  (519, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (523, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (525, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (526, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (531, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (533, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (534, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires9_1 : List (ℕ × MaskRewire 11) := [
  (537, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (538, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (540, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (547, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (549, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (550, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (553, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def eightTree4Wires9_2 : List (ℕ × MaskRewire 11) := [
  (554, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (556, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (561, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (562, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (564, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (568, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10]),
  (1031, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires9_3 : List (ℕ × MaskRewire 11) := [
  (1035, [0, 1, 3, 2, 4, 5, 6, 7, 8, 10, 9]),
  (1037, [0, 3, 1, 2, 4, 5, 6, 7, 8, 10, 9]),
  (1038, [3, 0, 1, 2, 4, 5, 6, 7, 8, 10, 9]),
  (1043, [0, 1, 3, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1045, [0, 3, 1, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1046, [3, 0, 1, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1049, [0, 3, 4, 1, 2, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires9_4 : List (ℕ × MaskRewire 11) := [
  (1050, [3, 0, 4, 1, 2, 5, 6, 7, 8, 10, 9]),
  (1052, [3, 4, 0, 1, 2, 5, 6, 7, 8, 10, 9]),
  (1059, [0, 1, 3, 4, 5, 2, 6, 7, 8, 10, 9]),
  (1061, [0, 3, 1, 4, 5, 2, 6, 7, 8, 10, 9]),
  (1062, [3, 0, 1, 4, 5, 2, 6, 7, 8, 10, 9]),
  (1065, [0, 3, 4, 1, 5, 2, 6, 7, 8, 10, 9]),
  (1066, [3, 0, 4, 1, 5, 2, 6, 7, 8, 10, 9])]

def eightTree4Wires9_5 : List (ℕ × MaskRewire 11) := [
  (1068, [3, 4, 0, 1, 5, 2, 6, 7, 8, 10, 9]),
  (1073, [0, 3, 4, 5, 1, 2, 6, 7, 8, 10, 9]),
  (1074, [3, 0, 4, 5, 1, 2, 6, 7, 8, 10, 9]),
  (1076, [3, 4, 0, 5, 1, 2, 6, 7, 8, 10, 9]),
  (1080, [3, 4, 5, 0, 1, 2, 6, 7, 8, 10, 9])]

def eightTree4Wires9 : List (ℕ × MaskRewire 11) := eightTree4Wires9_0 ++ eightTree4Wires9_1 ++ eightTree4Wires9_2 ++ eightTree4Wires9_3 ++ eightTree4Wires9_4 ++ eightTree4Wires9_5

def eightTree4Fix10 : List (ℕ × Bool) := (eightTree4Wires9.map (fun q => (q.1,false))) ++ eightTree4Fix9

def eightTree4Wires10_0 : List (ℕ × MaskRewire 11) := [
  (643, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (645, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (646, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (649, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (650, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (652, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (657, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def eightTree4Wires10_1 : List (ℕ × MaskRewire 11) := [
  (658, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (660, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (664, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (673, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (674, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (676, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (680, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def eightTree4Wires10_2 : List (ℕ × MaskRewire 11) := [
  (688, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10]),
  (1155, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1157, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1158, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1161, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1162, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1164, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires10_3 : List (ℕ × MaskRewire 11) := [
  (1169, [0, 2, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1170, [2, 0, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1172, [2, 3, 0, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1176, [2, 3, 4, 0, 1, 5, 6, 7, 8, 10, 9]),
  (1185, [0, 2, 3, 4, 5, 1, 6, 7, 8, 10, 9]),
  (1186, [2, 0, 3, 4, 5, 1, 6, 7, 8, 10, 9]),
  (1188, [2, 3, 0, 4, 5, 1, 6, 7, 8, 10, 9])]

def eightTree4Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1192, [2, 3, 4, 0, 5, 1, 6, 7, 8, 10, 9]),
  (1200, [2, 3, 4, 5, 0, 1, 6, 7, 8, 10, 9])]

def eightTree4Wires10 : List (ℕ × MaskRewire 11) := eightTree4Wires10_0 ++ eightTree4Wires10_1 ++ eightTree4Wires10_2 ++ eightTree4Wires10_3 ++ eightTree4Wires10_4

def eightTree4Fix11 : List (ℕ × Bool) := (eightTree4Wires10.map (fun q => (q.1,false))) ++ eightTree4Fix10

def eightTree4Wires11_0 : List (ℕ × MaskRewire 11) := [
  (527, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (535, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (539, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (541, [0, 4, 1, 2, 3, 5, 6, 7, 8, 9, 10]),
  (542, [4, 0, 1, 2, 3, 5, 6, 7, 8, 9, 10]),
  (551, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10]),
  (555, [0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires11_1 : List (ℕ × MaskRewire 11) := [
  (557, [0, 4, 1, 2, 5, 3, 6, 7, 8, 9, 10]),
  (558, [4, 0, 1, 2, 5, 3, 6, 7, 8, 9, 10]),
  (563, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (565, [0, 4, 1, 5, 2, 3, 6, 7, 8, 9, 10]),
  (566, [4, 0, 1, 5, 2, 3, 6, 7, 8, 9, 10]),
  (569, [0, 4, 5, 1, 2, 3, 6, 7, 8, 9, 10]),
  (570, [4, 0, 5, 1, 2, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires11_2 : List (ℕ × MaskRewire 11) := [
  (572, [4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 10]),
  (1039, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1047, [0, 1, 2, 4, 3, 5, 6, 7, 8, 10, 9]),
  (1051, [0, 1, 4, 2, 3, 5, 6, 7, 8, 10, 9]),
  (1053, [0, 4, 1, 2, 3, 5, 6, 7, 8, 10, 9]),
  (1054, [4, 0, 1, 2, 3, 5, 6, 7, 8, 10, 9]),
  (1063, [0, 1, 2, 4, 5, 3, 6, 7, 8, 10, 9])]

def eightTree4Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1067, [0, 1, 4, 2, 5, 3, 6, 7, 8, 10, 9]),
  (1069, [0, 4, 1, 2, 5, 3, 6, 7, 8, 10, 9]),
  (1070, [4, 0, 1, 2, 5, 3, 6, 7, 8, 10, 9]),
  (1075, [0, 1, 4, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1077, [0, 4, 1, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1078, [4, 0, 1, 5, 2, 3, 6, 7, 8, 10, 9]),
  (1081, [0, 4, 5, 1, 2, 3, 6, 7, 8, 10, 9])]

def eightTree4Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1082, [4, 0, 5, 1, 2, 3, 6, 7, 8, 10, 9]),
  (1084, [4, 5, 0, 1, 2, 3, 6, 7, 8, 10, 9])]

def eightTree4Wires11 : List (ℕ × MaskRewire 11) := eightTree4Wires11_0 ++ eightTree4Wires11_1 ++ eightTree4Wires11_2 ++ eightTree4Wires11_3 ++ eightTree4Wires11_4

def eightTree4Fix12 : List (ℕ × Bool) := (eightTree4Wires11.map (fun q => (q.1,false))) ++ eightTree4Fix11

def eightTree4Fix13 : List (ℕ × Bool) := (527,true) :: eightTree4Fix11

def eightTree4Fix14 : List (ℕ × Bool) := (643,true) :: eightTree4Fix10

def eightTree4Fix15 : List (ℕ × Bool) := (519,true) :: eightTree4Fix9

def eightTree4Fix16 : List (ℕ × Bool) := (1792,true) :: eightTree4Fix8

def eightTree4Fix17 : List (ℕ × Bool) := (1664,true) :: eightTree4Fix7

def eightTree4Fix18 : List (ℕ × Bool) := (704,true) :: eightTree4Fix6

def eightTree4Fix19 : List (ℕ × Bool) := (1537,true) :: eightTree4Fix5

def eightTree4Fix20 : List (ℕ × Bool) := (193,true) :: eightTree4Fix4

def eightTree4Fix21 : List (ℕ × Bool) := (641,true) :: eightTree4Fix3

def eightTree4Fix22 : List (ℕ × Bool) := (131,true) :: eightTree4Fix2

def eightTree4Fix23 : List (ℕ × Bool) := (7,true) :: eightTree4Fix1

def eightTree4Wires23_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 4, 3, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires23_1 : List (ℕ × MaskRewire 11) := [
  (37, [0, 2, 1, 4, 5, 3, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 4, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires23 : List (ℕ × MaskRewire 11) := eightTree4Wires23_0 ++ eightTree4Wires23_1

def eightTree4Fix24 : List (ℕ × Bool) := (eightTree4Wires23.map (fun q => (q.1,false))) ++ eightTree4Fix23

def eightTree4Wires24_0 : List (ℕ × MaskRewire 11) := [
  (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10]),
  (44, [1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 10]),
  (49, [0, 1, 2, 5, 3, 4, 6, 7, 8, 9, 10])]

def eightTree4Wires24_1 : List (ℕ × MaskRewire 11) := [
  (50, [1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 10])]

def eightTree4Wires24 : List (ℕ × MaskRewire 11) := eightTree4Wires24_0 ++ eightTree4Wires24_1

def eightTree4Fix25 : List (ℕ × Bool) := (eightTree4Wires24.map (fun q => (q.1,false))) ++ eightTree4Fix24

def eightTree4Wires25_0 : List (ℕ × MaskRewire 11) := [
  (137, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (138, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (140, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (146, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (148, [1, 2, 0, 4, 3, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires25_1 : List (ℕ × MaskRewire 11) := [
  (162, [1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10]),
  (164, [1, 2, 0, 4, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires25 : List (ℕ × MaskRewire 11) := eightTree4Wires25_0 ++ eightTree4Wires25_1

def eightTree4Fix26 : List (ℕ × Bool) := (eightTree4Wires25.map (fun q => (q.1,false))) ++ eightTree4Fix25

def eightTree4Wires26_0 : List (ℕ × MaskRewire 11) := [
  (641, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1153, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1154, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1156, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9])]

def eightTree4Wires26 : List (ℕ × MaskRewire 11) := eightTree4Wires26_0

def eightTree4Fix27 : List (ℕ × Bool) := (eightTree4Wires26.map (fun q => (q.1,false))) ++ eightTree4Fix26

def eightTree4Fix28 : List (ℕ × Bool) := (641,true) :: eightTree4Fix26

def eightTree4Fix29 : List (ℕ × Bool) := (137,true) :: eightTree4Fix25

def eightTree4Fix30 : List (ℕ × Bool) := (25,true) :: eightTree4Fix24

def eightTree4Fix31 : List (ℕ × Bool) := (11,true) :: eightTree4Fix23

def eightTree4Fix32 : List (ℕ × Bool) := (515,true) :: eightTree4Fix0

def eightTree4Wires32_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (25, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (37, [0, 1, 2, 4, 5, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires32_1 : List (ℕ × MaskRewire 11) := [
  (38, [1, 0, 2, 4, 5, 3, 6, 7, 8, 9, 10]),
  (41, [0, 1, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (42, [1, 0, 4, 2, 5, 3, 6, 7, 8, 9, 10]),
  (49, [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 10]),
  (50, [1, 0, 4, 5, 2, 3, 6, 7, 8, 9, 10])]

def eightTree4Wires32 : List (ℕ × MaskRewire 11) := eightTree4Wires32_0 ++ eightTree4Wires32_1

def eightTree4Fix33 : List (ℕ × Bool) := (eightTree4Wires32.map (fun q => (q.1,false))) ++ eightTree4Fix32

def eightTree4Fix34 : List (ℕ × Bool) := (13,true) :: eightTree4Fix32

end UnionClosedBoundary.FiniteMask
