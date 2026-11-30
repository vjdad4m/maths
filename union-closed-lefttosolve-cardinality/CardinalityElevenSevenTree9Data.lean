import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree9Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (1,3)]

def sevenTree9Slots : ℕ := 32317006071311007298962968279540718385838750394172208974522296556464285464425796645202053681190821834545829673272658497816269890319590951002997462606725963824614667734811662840714222748615184667946728491734562064997922652756554353582934754250714960842352079822629567225345929022383972297703461269515017096341369035317750378711084292947684036720354827673768933541322390916903319136065783417278841465660526798333915269717102106320298675817139231924510350907225320580106181966209479472291045196836426145043159009153514168805357419942243949748397869485499993843071765500802124506591392082324176104758608552662219794999425
theorem sevenTree9Slots_ok : binaryLPSlots 11 sevenTree9Shape sevenTree9Slots := by decide +kernel

def sevenTree9Fix0 : List (ℕ × Bool) := []

def sevenTree9Wires0_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (273, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires0_1 : List (ℕ × MaskRewire 11) := [
  (274, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (276, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (280, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 9, 8, 10])]

def sevenTree9Wires0_2 : List (ℕ × MaskRewire 11) := [
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 10]),
  (529, [0, 2, 3, 4, 1, 5, 6, 7, 9, 8, 10]),
  (530, [2, 0, 3, 4, 1, 5, 6, 7, 9, 8, 10]),
  (532, [2, 3, 0, 4, 1, 5, 6, 7, 9, 8, 10]),
  (536, [2, 3, 4, 0, 1, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 9, 10, 8]),
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 9, 10, 8]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires0 : List (ℕ × MaskRewire 11) := sevenTree9Wires0_0 ++ sevenTree9Wires0_1 ++ sevenTree9Wires0_2 ++ sevenTree9Wires0_3 ++ sevenTree9Wires0_4

def sevenTree9Fix1 : List (ℕ × Bool) := (sevenTree9Wires0.map (fun q => (q.1,false))) ++ sevenTree9Fix0

def sevenTree9Wires1_0 : List (ℕ × MaskRewire 11) := [
  (769, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (770, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (776, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (784, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1282, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def sevenTree9Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1284, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1288, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1296, [1, 2, 3, 4, 0, 5, 6, 7, 8, 10, 9]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1552, [1, 2, 3, 4, 0, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires1 : List (ℕ × MaskRewire 11) := sevenTree9Wires1_0 ++ sevenTree9Wires1_1 ++ sevenTree9Wires1_2

def sevenTree9Fix2 : List (ℕ × Bool) := (sevenTree9Wires1.map (fun q => (q.1,false))) ++ sevenTree9Fix1

def sevenTree9Wires2_0 : List (ℕ × MaskRewire 11) := [
  (321, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (336, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (577, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [1, 0, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def sevenTree9Wires2_1 : List (ℕ × MaskRewire 11) := [
  (580, [1, 2, 0, 3, 4, 5, 6, 7, 9, 8, 10]),
  (584, [1, 2, 3, 0, 4, 5, 6, 7, 9, 8, 10]),
  (592, [1, 2, 3, 4, 0, 5, 6, 7, 9, 8, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1090, [1, 0, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1092, [1, 2, 0, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1096, [1, 2, 3, 0, 4, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1104, [1, 2, 3, 4, 0, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires2 : List (ℕ × MaskRewire 11) := sevenTree9Wires2_0 ++ sevenTree9Wires2_1 ++ sevenTree9Wires2_2

def sevenTree9Fix3 : List (ℕ × Bool) := (sevenTree9Wires2.map (fun q => (q.1,false))) ++ sevenTree9Fix2

def sevenTree9Wires3_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires3_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires3 : List (ℕ × MaskRewire 11) := sevenTree9Wires3_0 ++ sevenTree9Wires3_1

def sevenTree9Fix4 : List (ℕ × Bool) := (sevenTree9Wires3.map (fun q => (q.1,false))) ++ sevenTree9Fix3

def sevenTree9Wires4_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires4_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires4 : List (ℕ × MaskRewire 11) := sevenTree9Wires4_0 ++ sevenTree9Wires4_1

def sevenTree9Fix5 : List (ℕ × Bool) := (sevenTree9Wires4.map (fun q => (q.1,false))) ++ sevenTree9Fix4

def sevenTree9Wires5_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (112, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires5 : List (ℕ × MaskRewire 11) := sevenTree9Wires5_0

def sevenTree9Fix6 : List (ℕ × Bool) := (sevenTree9Wires5.map (fun q => (q.1,false))) ++ sevenTree9Fix5

def sevenTree9Wires6_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires6 : List (ℕ × MaskRewire 11) := sevenTree9Wires6_0

def sevenTree9Fix7 : List (ℕ × Bool) := (sevenTree9Wires6.map (fun q => (q.1,false))) ++ sevenTree9Fix6

def sevenTree9Wires7_0 : List (ℕ × MaskRewire 11) := [
  (832, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1344, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1600, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires7 : List (ℕ × MaskRewire 11) := sevenTree9Wires7_0

def sevenTree9Fix8 : List (ℕ × Bool) := (sevenTree9Wires7.map (fun q => (q.1,false))) ++ sevenTree9Fix7

def sevenTree9Wires8_0 : List (ℕ × MaskRewire 11) := [
  (1792, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires8 : List (ℕ × MaskRewire 11) := sevenTree9Wires8_0

def sevenTree9Fix9 : List (ℕ × Bool) := (sevenTree9Wires8.map (fun q => (q.1,false))) ++ sevenTree9Fix8

def sevenTree9Wires9_0 : List (ℕ × MaskRewire 11) := [
  (263, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (267, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (269, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (270, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (275, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (277, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (278, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires9_1 : List (ℕ × MaskRewire 11) := [
  (281, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (282, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (284, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (519, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (523, [0, 1, 3, 2, 4, 5, 6, 7, 9, 8, 10]),
  (525, [0, 3, 1, 2, 4, 5, 6, 7, 9, 8, 10]),
  (526, [3, 0, 1, 2, 4, 5, 6, 7, 9, 8, 10])]

def sevenTree9Wires9_2 : List (ℕ × MaskRewire 11) := [
  (531, [0, 1, 3, 4, 2, 5, 6, 7, 9, 8, 10]),
  (533, [0, 3, 1, 4, 2, 5, 6, 7, 9, 8, 10]),
  (534, [3, 0, 1, 4, 2, 5, 6, 7, 9, 8, 10]),
  (537, [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10]),
  (538, [3, 0, 4, 1, 2, 5, 6, 7, 9, 8, 10]),
  (540, [3, 4, 0, 1, 2, 5, 6, 7, 9, 8, 10]),
  (1031, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires9_3 : List (ℕ × MaskRewire 11) := [
  (1035, [0, 1, 3, 2, 4, 5, 6, 7, 9, 10, 8]),
  (1037, [0, 3, 1, 2, 4, 5, 6, 7, 9, 10, 8]),
  (1038, [3, 0, 1, 2, 4, 5, 6, 7, 9, 10, 8]),
  (1043, [0, 1, 3, 4, 2, 5, 6, 7, 9, 10, 8]),
  (1045, [0, 3, 1, 4, 2, 5, 6, 7, 9, 10, 8]),
  (1046, [3, 0, 1, 4, 2, 5, 6, 7, 9, 10, 8]),
  (1049, [0, 3, 4, 1, 2, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires9_4 : List (ℕ × MaskRewire 11) := [
  (1050, [3, 0, 4, 1, 2, 5, 6, 7, 9, 10, 8]),
  (1052, [3, 4, 0, 1, 2, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires9 : List (ℕ × MaskRewire 11) := sevenTree9Wires9_0 ++ sevenTree9Wires9_1 ++ sevenTree9Wires9_2 ++ sevenTree9Wires9_3 ++ sevenTree9Wires9_4

def sevenTree9Fix10 : List (ℕ × Bool) := (sevenTree9Wires9.map (fun q => (q.1,false))) ++ sevenTree9Fix9

def sevenTree9Wires10_0 : List (ℕ × MaskRewire 11) := [
  (323, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (325, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (326, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (329, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (330, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (332, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (337, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires10_1 : List (ℕ × MaskRewire 11) := [
  (338, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (340, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (344, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (579, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (581, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (582, [2, 0, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (585, [0, 2, 3, 1, 4, 5, 6, 7, 9, 8, 10])]

def sevenTree9Wires10_2 : List (ℕ × MaskRewire 11) := [
  (586, [2, 0, 3, 1, 4, 5, 6, 7, 9, 8, 10]),
  (588, [2, 3, 0, 1, 4, 5, 6, 7, 9, 8, 10]),
  (593, [0, 2, 3, 4, 1, 5, 6, 7, 9, 8, 10]),
  (594, [2, 0, 3, 4, 1, 5, 6, 7, 9, 8, 10]),
  (596, [2, 3, 0, 4, 1, 5, 6, 7, 9, 8, 10]),
  (600, [2, 3, 4, 0, 1, 5, 6, 7, 9, 8, 10]),
  (1091, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires10_3 : List (ℕ × MaskRewire 11) := [
  (1093, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1094, [2, 0, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1097, [0, 2, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1098, [2, 0, 3, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1100, [2, 3, 0, 1, 4, 5, 6, 7, 9, 10, 8]),
  (1105, [0, 2, 3, 4, 1, 5, 6, 7, 9, 10, 8]),
  (1106, [2, 0, 3, 4, 1, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1108, [2, 3, 0, 4, 1, 5, 6, 7, 9, 10, 8]),
  (1112, [2, 3, 4, 0, 1, 5, 6, 7, 9, 10, 8])]

def sevenTree9Wires10 : List (ℕ × MaskRewire 11) := sevenTree9Wires10_0 ++ sevenTree9Wires10_1 ++ sevenTree9Wires10_2 ++ sevenTree9Wires10_3 ++ sevenTree9Wires10_4

def sevenTree9Fix11 : List (ℕ × Bool) := (sevenTree9Wires10.map (fun q => (q.1,false))) ++ sevenTree9Fix10

def sevenTree9Wires11_0 : List (ℕ × MaskRewire 11) := [
  (771, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (773, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (774, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (777, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (778, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (780, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (785, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires11_1 : List (ℕ × MaskRewire 11) := [
  (786, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (788, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (792, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1283, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1285, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1286, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1289, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9])]

def sevenTree9Wires11_2 : List (ℕ × MaskRewire 11) := [
  (1290, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1292, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1297, [0, 2, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1298, [2, 0, 3, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1300, [2, 3, 0, 4, 1, 5, 6, 7, 8, 10, 9]),
  (1304, [2, 3, 4, 0, 1, 5, 6, 7, 8, 10, 9]),
  (1539, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1542, [2, 0, 1, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1545, [0, 2, 3, 1, 4, 5, 6, 7, 10, 8, 9]),
  (1546, [2, 0, 3, 1, 4, 5, 6, 7, 10, 8, 9]),
  (1548, [2, 3, 0, 1, 4, 5, 6, 7, 10, 8, 9]),
  (1553, [0, 2, 3, 4, 1, 5, 6, 7, 10, 8, 9]),
  (1554, [2, 0, 3, 4, 1, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1556, [2, 3, 0, 4, 1, 5, 6, 7, 10, 8, 9]),
  (1560, [2, 3, 4, 0, 1, 5, 6, 7, 10, 8, 9])]

def sevenTree9Wires11 : List (ℕ × MaskRewire 11) := sevenTree9Wires11_0 ++ sevenTree9Wires11_1 ++ sevenTree9Wires11_2 ++ sevenTree9Wires11_3 ++ sevenTree9Wires11_4

def sevenTree9Fix12 : List (ℕ × Bool) := (sevenTree9Wires11.map (fun q => (q.1,false))) ++ sevenTree9Fix11

def sevenTree9Fix13 : List (ℕ × Bool) := (771,true) :: sevenTree9Fix11

def sevenTree9Fix14 : List (ℕ × Bool) := (323,true) :: sevenTree9Fix10

def sevenTree9Fix15 : List (ℕ × Bool) := (263,true) :: sevenTree9Fix9

def sevenTree9Fix16 : List (ℕ × Bool) := (1792,true) :: sevenTree9Fix8

def sevenTree9Fix17 : List (ℕ × Bool) := (832,true) :: sevenTree9Fix7

def sevenTree9Fix18 : List (ℕ × Bool) := (352,true) :: sevenTree9Fix6

def sevenTree9Fix19 : List (ℕ × Bool) := (97,true) :: sevenTree9Fix5

def sevenTree9Fix20 : List (ℕ × Bool) := (67,true) :: sevenTree9Fix4

def sevenTree9Fix21 : List (ℕ × Bool) := (7,true) :: sevenTree9Fix3

def sevenTree9Fix22 : List (ℕ × Bool) := (321,true) :: sevenTree9Fix2

def sevenTree9Fix23 : List (ℕ × Bool) := (769,true) :: sevenTree9Fix1

def sevenTree9Fix24 : List (ℕ × Bool) := (259,true) :: sevenTree9Fix0

def sevenTree9Wires24_0 : List (ℕ × MaskRewire 11) := [
  (517, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (522, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (529, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (530, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (1029, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def sevenTree9Wires24_1 : List (ℕ × MaskRewire 11) := [
  (1030, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1033, [0, 1, 3, 2, 4, 5, 6, 7, 8, 10, 9]),
  (1034, [1, 0, 3, 2, 4, 5, 6, 7, 8, 10, 9]),
  (1041, [0, 1, 3, 4, 2, 5, 6, 7, 8, 10, 9]),
  (1042, [1, 0, 3, 4, 2, 5, 6, 7, 8, 10, 9])]

def sevenTree9Wires24 : List (ℕ × MaskRewire 11) := sevenTree9Wires24_0 ++ sevenTree9Wires24_1

def sevenTree9Fix25 : List (ℕ × Bool) := (sevenTree9Wires24.map (fun q => (q.1,false))) ++ sevenTree9Fix24

def sevenTree9Wires25_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (25, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])]

def sevenTree9Wires25 : List (ℕ × MaskRewire 11) := sevenTree9Wires25_0

def sevenTree9Fix26 : List (ℕ × Bool) := (sevenTree9Wires25.map (fun q => (q.1,false))) ++ sevenTree9Fix25

def sevenTree9Fix27 : List (ℕ × Bool) := (13,true) :: sevenTree9Fix25

def sevenTree9Fix28 : List (ℕ × Bool) := (517,true) :: sevenTree9Fix24

end UnionClosedBoundary.FiniteMask
