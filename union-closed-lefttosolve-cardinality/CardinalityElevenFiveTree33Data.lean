import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree33Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,5)]

def fiveTree33Slots : ℕ := 32316514879175786352523496892932805130819629389122835092656776488075521626471961273647722328183148499164024822496651008014730882207117577713278912001723609452022099922463363660239903713839136804444675637293699065629514046047962537595729342955747346066514374891248827691640094322955981518876914077147447352016982282494585205076408220835989919662298951592494412401819023897301915516489621269245884424381877063945073636463945599943497608935729306064114728047962047282380552074627188947786822649020959134047273593361755809106749860109484200246644136677779352900048986553045045769406610294452069090039472212576783468855425
theorem fiveTree33Slots_ok : binaryLPSlots 11 fiveTree33Shape fiveTree33Slots := by decide +kernel

def fiveTree33Fix0 : List (ℕ × Bool) := []

def fiveTree33Wires0_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree33Wires0_1 : List (ℕ × MaskRewire 11) := [
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10]),
  (577, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (580, [1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10]),
  (641, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (642, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10])]

def fiveTree33Wires0_2 : List (ℕ × MaskRewire 11) := [
  (644, [1, 2, 0, 3, 4, 5, 8, 6, 9, 7, 10]),
  (769, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (770, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (772, [1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1090, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1092, [1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1153, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1154, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1156, [1, 2, 0, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1281, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1282, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1284, [1, 2, 0, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1537, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveTree33Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1538, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1540, [1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveTree33Wires0 : List (ℕ × MaskRewire 11) := fiveTree33Wires0_0 ++ fiveTree33Wires0_1 ++ fiveTree33Wires0_2 ++ fiveTree33Wires0_3 ++ fiveTree33Wires0_4

def fiveTree33Fix1 : List (ℕ × Bool) := (fiveTree33Wires0.map (fun q => (q.1,false))) ++ fiveTree33Fix0

def fiveTree33Wires1_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree33Wires1_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (517, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (518, [2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1029, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveTree33Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1030, [2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveTree33Wires1 : List (ℕ × MaskRewire 11) := fiveTree33Wires1_0 ++ fiveTree33Wires1_1 ++ fiveTree33Wires1_2

def fiveTree33Fix2 : List (ℕ × Bool) := (fiveTree33Wires1.map (fun q => (q.1,false))) ++ fiveTree33Fix1

def fiveTree33Wires2_0 : List (ℕ × MaskRewire 11) := [
  (81, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (146, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (148, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (273, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree33Wires2_1 : List (ℕ × MaskRewire 11) := [
  (274, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (276, [1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10]),
  (529, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (530, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (532, [1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10]),
  (1041, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1042, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveTree33Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1044, [1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveTree33Wires2 : List (ℕ × MaskRewire 11) := fiveTree33Wires2_0 ++ fiveTree33Wires2_1 ++ fiveTree33Wires2_2

def fiveTree33Fix3 : List (ℕ × Bool) := (fiveTree33Wires2.map (fun q => (q.1,false))) ++ fiveTree33Fix2

def fiveTree33Wires3_0 : List (ℕ × MaskRewire 11) := [
  (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (704, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (832, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (896, [0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10]),
  (1216, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1408, [0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8])]

def fiveTree33Wires3_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1664, [0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8]),
  (1792, [0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8])]

def fiveTree33Wires3 : List (ℕ × MaskRewire 11) := fiveTree33Wires3_0 ++ fiveTree33Wires3_1

def fiveTree33Fix4 : List (ℕ × Bool) := (fiveTree33Wires3.map (fun q => (q.1,false))) ++ fiveTree33Fix3

def fiveTree33Wires4_0 : List (ℕ × MaskRewire 11) := [
  (208, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (336, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (400, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (592, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (656, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (784, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1104, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires4_1 : List (ℕ × MaskRewire 11) := [
  (1168, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1296, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1552, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveTree33Wires4 : List (ℕ × MaskRewire 11) := fiveTree33Wires4_0 ++ fiveTree33Wires4_1

def fiveTree33Fix5 : List (ℕ × Bool) := (fiveTree33Wires4.map (fun q => (q.1,false))) ++ fiveTree33Fix4

def fiveTree33Wires5_0 : List (ℕ × MaskRewire 11) := [
  (88, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (152, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (280, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (536, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (1048, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveTree33Wires5 : List (ℕ × MaskRewire 11) := fiveTree33Wires5_0

def fiveTree33Fix6 : List (ℕ × Bool) := (fiveTree33Wires5.map (fun q => (q.1,false))) ++ fiveTree33Fix5

def fiveTree33Wires6_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree33Wires6 : List (ℕ × MaskRewire 11) := fiveTree33Wires6_0

def fiveTree33Fix7 : List (ℕ × Bool) := (fiveTree33Wires6.map (fun q => (q.1,false))) ++ fiveTree33Fix6

def fiveTree33Wires7_0 : List (ℕ × MaskRewire 11) := [
  (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree33Wires7 : List (ℕ × MaskRewire 11) := fiveTree33Wires7_0

def fiveTree33Fix8 : List (ℕ × Bool) := (fiveTree33Wires7.map (fun q => (q.1,false))) ++ fiveTree33Fix7

def fiveTree33Wires8_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree33Wires8 : List (ℕ × MaskRewire 11) := fiveTree33Wires8_0

def fiveTree33Fix9 : List (ℕ × Bool) := (fiveTree33Wires8.map (fun q => (q.1,false))) ++ fiveTree33Fix8

def fiveTree33Wires9_0 : List (ℕ × MaskRewire 11) := [
  (449, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (450, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (452, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (705, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (706, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (708, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (833, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10])]

def fiveTree33Wires9_1 : List (ℕ × MaskRewire 11) := [
  (834, [1, 0, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (836, [1, 2, 0, 3, 4, 5, 6, 9, 7, 8, 10]),
  (897, [0, 1, 2, 3, 4, 5, 9, 6, 7, 8, 10]),
  (898, [1, 0, 2, 3, 4, 5, 9, 6, 7, 8, 10]),
  (900, [1, 2, 0, 3, 4, 5, 9, 6, 7, 8, 10]),
  (1217, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1218, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree33Wires9_2 : List (ℕ × MaskRewire 11) := [
  (1220, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1345, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1346, [1, 0, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1348, [1, 2, 0, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1409, [0, 1, 2, 3, 4, 5, 9, 6, 7, 10, 8]),
  (1410, [1, 0, 2, 3, 4, 5, 9, 6, 7, 10, 8]),
  (1412, [1, 2, 0, 3, 4, 5, 9, 6, 7, 10, 8])]

def fiveTree33Wires9_3 : List (ℕ × MaskRewire 11) := [
  (1601, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1602, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1604, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1665, [0, 1, 2, 3, 4, 5, 9, 6, 10, 7, 8]),
  (1666, [1, 0, 2, 3, 4, 5, 9, 6, 10, 7, 8]),
  (1668, [1, 2, 0, 3, 4, 5, 9, 6, 10, 7, 8]),
  (1793, [0, 1, 2, 3, 4, 5, 9, 10, 6, 7, 8])]

def fiveTree33Wires9_4 : List (ℕ × MaskRewire 11) := [
  (1794, [1, 0, 2, 3, 4, 5, 9, 10, 6, 7, 8]),
  (1796, [1, 2, 0, 3, 4, 5, 9, 10, 6, 7, 8])]

def fiveTree33Wires9 : List (ℕ × MaskRewire 11) := fiveTree33Wires9_0 ++ fiveTree33Wires9_1 ++ fiveTree33Wires9_2 ++ fiveTree33Wires9_3 ++ fiveTree33Wires9_4

def fiveTree33Fix10 : List (ℕ × Bool) := (fiveTree33Wires9.map (fun q => (q.1,false))) ++ fiveTree33Fix9

def fiveTree33Wires10_0 : List (ℕ × MaskRewire 11) := [
  (195, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (197, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (198, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (323, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (325, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (326, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (387, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree33Wires10_1 : List (ℕ × MaskRewire 11) := [
  (389, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (390, [2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (579, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (581, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (582, [2, 0, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (643, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (645, [0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10])]

def fiveTree33Wires10_2 : List (ℕ × MaskRewire 11) := [
  (646, [2, 0, 1, 3, 4, 5, 8, 6, 9, 7, 10]),
  (771, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (773, [0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (774, [2, 0, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1091, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1093, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1094, [2, 0, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires10_3 : List (ℕ × MaskRewire 11) := [
  (1155, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1157, [0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1158, [2, 0, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1283, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1285, [0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1286, [2, 0, 1, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1539, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveTree33Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1542, [2, 0, 1, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveTree33Wires10 : List (ℕ × MaskRewire 11) := fiveTree33Wires10_0 ++ fiveTree33Wires10_1 ++ fiveTree33Wires10_2 ++ fiveTree33Wires10_3 ++ fiveTree33Wires10_4

def fiveTree33Fix11 : List (ℕ × Bool) := (fiveTree33Wires10.map (fun q => (q.1,false))) ++ fiveTree33Fix10

def fiveTree33Fix12 : List (ℕ × Bool) := (195,true) :: fiveTree33Fix10

def fiveTree33Fix13 : List (ℕ × Bool) := (449,true) :: fiveTree33Fix9

def fiveTree33Fix14 : List (ℕ × Bool) := (7,true) :: fiveTree33Fix8

def fiveTree33Fix15 : List (ℕ × Bool) := (25,true) :: fiveTree33Fix7

def fiveTree33Fix16 : List (ℕ × Bool) := (19,true) :: fiveTree33Fix6

def fiveTree33Fix17 : List (ℕ × Bool) := (88,true) :: fiveTree33Fix5

def fiveTree33Fix18 : List (ℕ × Bool) := (208,true) :: fiveTree33Fix4

def fiveTree33Fix19 : List (ℕ × Bool) := (448,true) :: fiveTree33Fix3

def fiveTree33Fix20 : List (ℕ × Bool) := (81,true) :: fiveTree33Fix2

def fiveTree33Fix21 : List (ℕ × Bool) := (67,true) :: fiveTree33Fix1

def fiveTree33Wires21_0 : List (ℕ × MaskRewire 11) := [
  (133, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (262, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (517, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (518, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1029, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires21_1 : List (ℕ × MaskRewire 11) := [
  (1030, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires21 : List (ℕ × MaskRewire 11) := fiveTree33Wires21_0 ++ fiveTree33Wires21_1

def fiveTree33Fix22 : List (ℕ × Bool) := (fiveTree33Wires21.map (fun q => (q.1,false))) ++ fiveTree33Fix21

def fiveTree33Wires22_0 : List (ℕ × MaskRewire 11) := [
  (400, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (656, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (784, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1168, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1296, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1552, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveTree33Wires22 : List (ℕ × MaskRewire 11) := fiveTree33Wires22_0

def fiveTree33Fix23 : List (ℕ × Bool) := (fiveTree33Wires22.map (fun q => (q.1,false))) ++ fiveTree33Fix22

def fiveTree33Wires23_0 : List (ℕ × MaskRewire 11) := [
  (148, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (276, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (532, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1044, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveTree33Wires23 : List (ℕ × MaskRewire 11) := fiveTree33Wires23_0

def fiveTree33Fix24 : List (ℕ × Bool) := (fiveTree33Wires23.map (fun q => (q.1,false))) ++ fiveTree33Fix23

def fiveTree33Fix25 : List (ℕ × Bool) := (148,true) :: fiveTree33Fix23

def fiveTree33Fix26 : List (ℕ × Bool) := (400,true) :: fiveTree33Fix22

def fiveTree33Fix27 : List (ℕ × Bool) := (133,true) :: fiveTree33Fix21

def fiveTree33Fix28 : List (ℕ × Bool) := (193,true) :: fiveTree33Fix0

def fiveTree33Wires28_0 : List (ℕ × MaskRewire 11) := [
  (322, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (578, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (580, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10])]

def fiveTree33Wires28_1 : List (ℕ × MaskRewire 11) := [
  (644, [0, 2, 1, 3, 4, 5, 7, 6, 9, 8, 10]),
  (1090, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1092, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1156, [0, 2, 1, 3, 4, 5, 7, 6, 9, 10, 8])]

def fiveTree33Wires28 : List (ℕ × MaskRewire 11) := fiveTree33Wires28_0 ++ fiveTree33Wires28_1

def fiveTree33Fix29 : List (ℕ × Bool) := (fiveTree33Wires28.map (fun q => (q.1,false))) ++ fiveTree33Fix28

def fiveTree33Wires29_0 : List (ℕ × MaskRewire 11) := [
  (770, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveTree33Wires29 : List (ℕ × MaskRewire 11) := fiveTree33Wires29_0

def fiveTree33Fix30 : List (ℕ × Bool) := (fiveTree33Wires29.map (fun q => (q.1,false))) ++ fiveTree33Fix29

def fiveTree33Wires30_0 : List (ℕ × MaskRewire 11) := [
  (832, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1344, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1600, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 5, 7, 6, 10, 8, 9])]

def fiveTree33Wires30 : List (ℕ × MaskRewire 11) := fiveTree33Wires30_0

def fiveTree33Fix31 : List (ℕ × Bool) := (fiveTree33Wires30.map (fun q => (q.1,false))) ++ fiveTree33Fix30

def fiveTree33Wires31_0 : List (ℕ × MaskRewire 11) := [
  (274, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (276, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (530, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (532, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1042, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1044, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveTree33Wires31 : List (ℕ × MaskRewire 11) := fiveTree33Wires31_0

def fiveTree33Fix32 : List (ℕ × Bool) := (fiveTree33Wires31.map (fun q => (q.1,false))) ++ fiveTree33Fix31

def fiveTree33Wires32_0 : List (ℕ × MaskRewire 11) := [
  (82, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (146, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (148, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree33Wires32 : List (ℕ × MaskRewire 11) := fiveTree33Wires32_0

def fiveTree33Fix33 : List (ℕ × Bool) := (fiveTree33Wires32.map (fun q => (q.1,false))) ++ fiveTree33Fix32

def fiveTree33Fix34 : List (ℕ × Bool) := (82,true) :: fiveTree33Fix32

def fiveTree33Fix35 : List (ℕ × Bool) := (274,true) :: fiveTree33Fix31

def fiveTree33Fix36 : List (ℕ × Bool) := (832,true) :: fiveTree33Fix30

def fiveTree33Fix37 : List (ℕ × Bool) := (770,true) :: fiveTree33Fix29

def fiveTree33Fix38 : List (ℕ × Bool) := (322,true) :: fiveTree33Fix28

end UnionClosedBoundary.FiniteMask
