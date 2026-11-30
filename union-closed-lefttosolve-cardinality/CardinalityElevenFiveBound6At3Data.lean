import CardinalityElevenFiveCubePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveBoundAt3_6Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveBoundAt3_6Slots_ok : binaryLPSlots 11 fiveCubeShape fiveBoundAt3_6Slots := by decide +kernel

def fiveBoundAt3_6Fix0 : List (ℕ × Bool) := [(2032,false), (2033,true), (2034,false), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)]

def fiveBoundAt3_6Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_6Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_6Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_6Wires0 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires0_0 ++ fiveBoundAt3_6Wires0_1 ++ fiveBoundAt3_6Wires0_2

def fiveBoundAt3_6Fix1 : List (ℕ × Bool) := (fiveBoundAt3_6Wires0.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix0

def fiveBoundAt3_6Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_6Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_6Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_6Wires1 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires1_0 ++ fiveBoundAt3_6Wires1_1 ++ fiveBoundAt3_6Wires1_2

def fiveBoundAt3_6Fix2 : List (ℕ × Bool) := (fiveBoundAt3_6Wires1.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix1

def fiveBoundAt3_6Wires2_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveBoundAt3_6Wires2_1 : List (ℕ × MaskRewire 11) := [
  (292, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (324, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (388, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (548, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_6Wires2_2 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (580, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (644, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (772, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveBoundAt3_6Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1060, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1092, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1156, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1284, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_6Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1540, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_6Wires2 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires2_0 ++ fiveBoundAt3_6Wires2_1 ++ fiveBoundAt3_6Wires2_2 ++ fiveBoundAt3_6Wires2_3 ++ fiveBoundAt3_6Wires2_4

def fiveBoundAt3_6Fix3 : List (ℕ × Bool) := (fiveBoundAt3_6Wires2.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix2

def fiveBoundAt3_6Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_6Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_6Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_6Wires3 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires3_0 ++ fiveBoundAt3_6Wires3_1 ++ fiveBoundAt3_6Wires3_2

def fiveBoundAt3_6Fix4 : List (ℕ × Bool) := (fiveBoundAt3_6Wires3.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix3

def fiveBoundAt3_6Wires4_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveBoundAt3_6Wires4_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (517, [0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1029, [0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_6Wires4 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires4_0 ++ fiveBoundAt3_6Wires4_1

def fiveBoundAt3_6Fix5 : List (ℕ × Bool) := (fiveBoundAt3_6Wires4.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix4

def fiveBoundAt3_6Wires5_0 : List (ℕ × MaskRewire 11) := [
  (42, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (138, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (140, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (266, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveBoundAt3_6Wires5_1 : List (ℕ × MaskRewire 11) := [
  (268, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (522, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (524, [0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1034, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1036, [0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_6Wires5 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires5_0 ++ fiveBoundAt3_6Wires5_1

def fiveBoundAt3_6Fix6 : List (ℕ × Bool) := (fiveBoundAt3_6Wires5.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix5

def fiveBoundAt3_6Wires6_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_6Wires6 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires6_0

def fiveBoundAt3_6Fix7 : List (ℕ × Bool) := (fiveBoundAt3_6Wires6.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix6

def fiveBoundAt3_6Wires7_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires7 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires7_0

def fiveBoundAt3_6Fix8 : List (ℕ × Bool) := (fiveBoundAt3_6Wires7.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix7

def fiveBoundAt3_6Wires8_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires8 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires8_0

def fiveBoundAt3_6Fix9 : List (ℕ × Bool) := (fiveBoundAt3_6Wires8.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix8

def fiveBoundAt3_6Wires9_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires9 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires9_0

def fiveBoundAt3_6Fix10 : List (ℕ × Bool) := (fiveBoundAt3_6Wires9.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix9

def fiveBoundAt3_6Wires10_0 : List (ℕ × MaskRewire 11) := [
  (106, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (108, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (170, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (172, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (202, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (204, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (298, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveBoundAt3_6Wires10_1 : List (ℕ × MaskRewire 11) := [
  (300, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (330, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (332, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (394, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (396, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (554, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (556, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_6Wires10_2 : List (ℕ × MaskRewire 11) := [
  (586, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (588, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (650, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (652, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (778, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (780, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1066, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveBoundAt3_6Wires10_3 : List (ℕ × MaskRewire 11) := [
  (1068, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1098, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1100, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1162, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1164, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1290, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1292, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_6Wires10_4 : List (ℕ × MaskRewire 11) := [
  (1546, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1548, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_6Wires10 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires10_0 ++ fiveBoundAt3_6Wires10_1 ++ fiveBoundAt3_6Wires10_2 ++ fiveBoundAt3_6Wires10_3 ++ fiveBoundAt3_6Wires10_4

def fiveBoundAt3_6Fix11 : List (ℕ × Bool) := (fiveBoundAt3_6Wires10.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix10

def fiveBoundAt3_6Wires11_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (101, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (165, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (197, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveBoundAt3_6Wires11_1 : List (ℕ × MaskRewire 11) := [
  (293, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (325, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (389, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (549, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_6Wires11_2 : List (ℕ × MaskRewire 11) := [
  (579, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (581, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (643, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (645, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (771, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (773, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveBoundAt3_6Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1061, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1091, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1093, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1155, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1157, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1283, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1285, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_6Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1541, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_6Wires11 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires11_0 ++ fiveBoundAt3_6Wires11_1 ++ fiveBoundAt3_6Wires11_2 ++ fiveBoundAt3_6Wires11_3 ++ fiveBoundAt3_6Wires11_4

def fiveBoundAt3_6Fix12 : List (ℕ × Bool) := (fiveBoundAt3_6Wires11.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix11

def fiveBoundAt3_6Wires12_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (228, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (356, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (420, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveBoundAt3_6Wires12_1 : List (ℕ × MaskRewire 11) := [
  (452, [0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (612, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (676, [0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (708, [0, 2, 1, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_6Wires12_2 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (804, [0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (836, [0, 2, 1, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (900, [0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires12_3 : List (ℕ × MaskRewire 11) := [
  (1124, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1188, [0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1220, [0, 2, 1, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1316, [0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_6Wires12_4 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1348, [0, 2, 1, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1412, [0, 2, 1, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1572, [0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveBoundAt3_6Wires12_5 : List (ℕ × MaskRewire 11) := [
  (1604, [0, 2, 1, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1668, [0, 2, 1, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1796, [0, 2, 1, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_6Wires12 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires12_0 ++ fiveBoundAt3_6Wires12_1 ++ fiveBoundAt3_6Wires12_2 ++ fiveBoundAt3_6Wires12_3 ++ fiveBoundAt3_6Wires12_4 ++ fiveBoundAt3_6Wires12_5

def fiveBoundAt3_6Fix13 : List (ℕ × Bool) := (fiveBoundAt3_6Wires12.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix12

def fiveBoundAt3_6Wires13_0 : List (ℕ × MaskRewire 11) := [
  (234, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (236, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (362, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (364, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (426, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (428, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (458, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveBoundAt3_6Wires13_1 : List (ℕ × MaskRewire 11) := [
  (460, [0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10]),
  (618, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (620, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (682, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (684, [0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10]),
  (714, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (716, [0, 2, 1, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_6Wires13_2 : List (ℕ × MaskRewire 11) := [
  (810, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (812, [0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (842, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (844, [0, 2, 1, 3, 4, 8, 5, 9, 6, 7, 10]),
  (906, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (908, [0, 2, 1, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1130, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires13_3 : List (ℕ × MaskRewire 11) := [
  (1132, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1194, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1196, [0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1226, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1228, [0, 2, 1, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1322, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1324, [0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_6Wires13_4 : List (ℕ × MaskRewire 11) := [
  (1354, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1356, [0, 2, 1, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1418, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1420, [0, 2, 1, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1578, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1580, [0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1610, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveBoundAt3_6Wires13_5 : List (ℕ × MaskRewire 11) := [
  (1612, [0, 2, 1, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1674, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1676, [0, 2, 1, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1802, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1804, [0, 2, 1, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_6Wires13 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires13_0 ++ fiveBoundAt3_6Wires13_1 ++ fiveBoundAt3_6Wires13_2 ++ fiveBoundAt3_6Wires13_3 ++ fiveBoundAt3_6Wires13_4 ++ fiveBoundAt3_6Wires13_5

def fiveBoundAt3_6Fix14 : List (ℕ × Bool) := (fiveBoundAt3_6Wires13.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix13

def fiveBoundAt3_6Fix15 : List (ℕ × Bool) := (234,true) :: fiveBoundAt3_6Fix13

def fiveBoundAt3_6Fix16 : List (ℕ × Bool) := (226,true) :: fiveBoundAt3_6Fix12

def fiveBoundAt3_6Fix17 : List (ℕ × Bool) := (99,true) :: fiveBoundAt3_6Fix11

def fiveBoundAt3_6Fix18 : List (ℕ × Bool) := (106,true) :: fiveBoundAt3_6Fix10

def fiveBoundAt3_6Fix19 : List (ℕ × Bool) := (14,true) :: fiveBoundAt3_6Fix9

def fiveBoundAt3_6Fix20 : List (ℕ × Bool) := (7,true) :: fiveBoundAt3_6Fix8

def fiveBoundAt3_6Fix21 : List (ℕ × Bool) := (11,true) :: fiveBoundAt3_6Fix7

def fiveBoundAt3_6Fix22 : List (ℕ × Bool) := (38,true) :: fiveBoundAt3_6Fix6

def fiveBoundAt3_6Fix23 : List (ℕ × Bool) := (42,true) :: fiveBoundAt3_6Fix5

def fiveBoundAt3_6Fix24 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_6Fix4

def fiveBoundAt3_6Fix25 : List (ℕ × Bool) := (224,true) :: fiveBoundAt3_6Fix3

def fiveBoundAt3_6Wires25_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_6Wires25_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveBoundAt3_6Wires25 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires25_0 ++ fiveBoundAt3_6Wires25_1

def fiveBoundAt3_6Fix26 : List (ℕ × Bool) := (fiveBoundAt3_6Wires25.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix25

def fiveBoundAt3_6Wires26_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires26_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveBoundAt3_6Wires26 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires26_0 ++ fiveBoundAt3_6Wires26_1

def fiveBoundAt3_6Fix27 : List (ℕ × Bool) := (fiveBoundAt3_6Wires26.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix26

def fiveBoundAt3_6Wires27_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_6Wires27 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires27_0

def fiveBoundAt3_6Fix28 : List (ℕ × Bool) := (fiveBoundAt3_6Wires27.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix27

def fiveBoundAt3_6Fix29 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_6Fix27

def fiveBoundAt3_6Fix30 : List (ℕ × Bool) := (352,true) :: fiveBoundAt3_6Fix26

def fiveBoundAt3_6Fix31 : List (ℕ × Bool) := (800,true) :: fiveBoundAt3_6Fix25

def fiveBoundAt3_6Fix32 : List (ℕ × Bool) := (98,true) :: fiveBoundAt3_6Fix2

def fiveBoundAt3_6Fix33 : List (ℕ × Bool) := (225,true) :: fiveBoundAt3_6Fix1

def fiveBoundAt3_6Wires33_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveBoundAt3_6Wires33_1 : List (ℕ × MaskRewire 11) := [
  (548, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (580, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (644, [0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires33_2 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8]),
  (1156, [0, 2, 1, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveBoundAt3_6Wires33 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires33_0 ++ fiveBoundAt3_6Wires33_1 ++ fiveBoundAt3_6Wires33_2

def fiveBoundAt3_6Fix34 : List (ℕ × Bool) := (fiveBoundAt3_6Wires33.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix33

def fiveBoundAt3_6Wires34_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_6Wires34_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveBoundAt3_6Wires34 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires34_0 ++ fiveBoundAt3_6Wires34_1

def fiveBoundAt3_6Fix35 : List (ℕ × Bool) := (fiveBoundAt3_6Wires34.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix34

def fiveBoundAt3_6Wires35_0 : List (ℕ × MaskRewire 11) := [
  (42, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (138, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (140, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_6Wires35 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires35_0

def fiveBoundAt3_6Fix36 : List (ℕ × Bool) := (fiveBoundAt3_6Wires35.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix35

def fiveBoundAt3_6Wires36_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_6Wires36 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires36_0

def fiveBoundAt3_6Fix37 : List (ℕ × Bool) := (fiveBoundAt3_6Wires36.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix36

def fiveBoundAt3_6Wires37_0 : List (ℕ × MaskRewire 11) := [
  (266, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (268, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (522, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (524, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1034, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires37 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires37_0

def fiveBoundAt3_6Fix38 : List (ℕ × Bool) := (fiveBoundAt3_6Wires37.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix37

def fiveBoundAt3_6Wires38_0 : List (ℕ × MaskRewire 11) := [
  (770, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_6Wires38 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires38_0

def fiveBoundAt3_6Fix39 : List (ℕ × Bool) := (fiveBoundAt3_6Wires38.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix38

def fiveBoundAt3_6Wires39_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires39_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveBoundAt3_6Wires39 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires39_0 ++ fiveBoundAt3_6Wires39_1

def fiveBoundAt3_6Fix40 : List (ℕ × Bool) := (fiveBoundAt3_6Wires39.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix39

def fiveBoundAt3_6Wires40_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_6Wires40 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires40_0

def fiveBoundAt3_6Fix41 : List (ℕ × Bool) := (fiveBoundAt3_6Wires40.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix40

def fiveBoundAt3_6Wires41_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires41 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires41_0

def fiveBoundAt3_6Fix42 : List (ℕ × Bool) := (fiveBoundAt3_6Wires41.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix41

def fiveBoundAt3_6Wires42_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveBoundAt3_6Wires42 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires42_0

def fiveBoundAt3_6Fix43 : List (ℕ × Bool) := (fiveBoundAt3_6Wires42.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix42

def fiveBoundAt3_6Wires43_0 : List (ℕ × MaskRewire 11) := [
  (262, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1030, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires43 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires43_0

def fiveBoundAt3_6Fix44 : List (ℕ × Bool) := (fiveBoundAt3_6Wires43.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix43

def fiveBoundAt3_6Wires44_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires44 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires44_0

def fiveBoundAt3_6Fix45 : List (ℕ × Bool) := (fiveBoundAt3_6Wires44.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix44

def fiveBoundAt3_6Wires45_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires45 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires45_0

def fiveBoundAt3_6Fix46 : List (ℕ × Bool) := (fiveBoundAt3_6Wires45.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix45

def fiveBoundAt3_6Wires46_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires46 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires46_0

def fiveBoundAt3_6Fix47 : List (ℕ × Bool) := (fiveBoundAt3_6Wires46.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix46

def fiveBoundAt3_6Wires47_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires47 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires47_0

def fiveBoundAt3_6Fix48 : List (ℕ × Bool) := (fiveBoundAt3_6Wires47.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix47

def fiveBoundAt3_6Wires48_0 : List (ℕ × MaskRewire 11) := [
  (1792, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_6Wires48 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires48_0

def fiveBoundAt3_6Fix49 : List (ℕ × Bool) := (fiveBoundAt3_6Wires48.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix48

def fiveBoundAt3_6Wires49_0 : List (ℕ × MaskRewire 11) := [
  (298, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (300, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (330, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (332, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (394, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (396, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (554, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10])]

def fiveBoundAt3_6Wires49_1 : List (ℕ × MaskRewire 11) := [
  (556, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (586, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (588, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (650, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (652, [0, 2, 1, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1066, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1068, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires49_2 : List (ℕ × MaskRewire 11) := [
  (1098, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1100, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1162, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8]),
  (1164, [0, 2, 1, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveBoundAt3_6Wires49 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires49_0 ++ fiveBoundAt3_6Wires49_1 ++ fiveBoundAt3_6Wires49_2

def fiveBoundAt3_6Fix50 : List (ℕ × Bool) := (fiveBoundAt3_6Wires49.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix49

def fiveBoundAt3_6Fix51 : List (ℕ × Bool) := (298,true) :: fiveBoundAt3_6Fix49

def fiveBoundAt3_6Fix52 : List (ℕ × Bool) := (1792,true) :: fiveBoundAt3_6Fix48

def fiveBoundAt3_6Fix53 : List (ℕ × Bool) := (224,true) :: fiveBoundAt3_6Fix47

def fiveBoundAt3_6Fix54 : List (ℕ × Bool) := (7,true) :: fiveBoundAt3_6Fix46

def fiveBoundAt3_6Fix55 : List (ℕ × Bool) := (14,true) :: fiveBoundAt3_6Fix45

def fiveBoundAt3_6Fix56 : List (ℕ × Bool) := (11,true) :: fiveBoundAt3_6Fix44

def fiveBoundAt3_6Fix57 : List (ℕ × Bool) := (262,true) :: fiveBoundAt3_6Fix43

def fiveBoundAt3_6Fix58 : List (ℕ × Bool) := (98,true) :: fiveBoundAt3_6Fix42

def fiveBoundAt3_6Fix59 : List (ℕ × Bool) := (259,true) :: fiveBoundAt3_6Fix41

def fiveBoundAt3_6Fix60 : List (ℕ × Bool) := (38,true) :: fiveBoundAt3_6Fix40

def fiveBoundAt3_6Fix61 : List (ℕ × Bool) := (352,true) :: fiveBoundAt3_6Fix39

def fiveBoundAt3_6Fix62 : List (ℕ × Bool) := (770,true) :: fiveBoundAt3_6Fix38

def fiveBoundAt3_6Fix63 : List (ℕ × Bool) := (266,true) :: fiveBoundAt3_6Fix37

def fiveBoundAt3_6Fix64 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_6Fix36

def fiveBoundAt3_6Fix65 : List (ℕ × Bool) := (42,true) :: fiveBoundAt3_6Fix35

def fiveBoundAt3_6Fix66 : List (ℕ × Bool) := (800,true) :: fiveBoundAt3_6Fix34

def fiveBoundAt3_6Fix67 : List (ℕ × Bool) := (290,true) :: fiveBoundAt3_6Fix33

def fiveBoundAt3_6Fix68 : List (ℕ × Bool) := (97,true) :: fiveBoundAt3_6Fix0

def fiveBoundAt3_6Wires68_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires68 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires68_0

def fiveBoundAt3_6Fix69 : List (ℕ × Bool) := (fiveBoundAt3_6Wires68.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix68

def fiveBoundAt3_6Wires69_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (644, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (770, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires69_1 : List (ℕ × MaskRewire 11) := [
  (1156, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveBoundAt3_6Wires69 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires69_0 ++ fiveBoundAt3_6Wires69_1

def fiveBoundAt3_6Fix70 : List (ℕ × Bool) := (fiveBoundAt3_6Wires69.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix69

def fiveBoundAt3_6Wires70_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires70_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveBoundAt3_6Wires70 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires70_0 ++ fiveBoundAt3_6Wires70_1

def fiveBoundAt3_6Fix71 : List (ℕ × Bool) := (fiveBoundAt3_6Wires70.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix70

def fiveBoundAt3_6Wires71_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10])]

def fiveBoundAt3_6Wires71_1 : List (ℕ × MaskRewire 11) := [
  (324, [0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (548, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (580, [0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires71_2 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires71 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires71_0 ++ fiveBoundAt3_6Wires71_1 ++ fiveBoundAt3_6Wires71_2

def fiveBoundAt3_6Fix72 : List (ℕ × Bool) := (fiveBoundAt3_6Wires71.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix71

def fiveBoundAt3_6Wires72_0 : List (ℕ × MaskRewire 11) := [
  (138, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (140, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (266, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (268, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (522, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (524, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1034, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires72_1 : List (ℕ × MaskRewire 11) := [
  (1036, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_6Wires72 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires72_0 ++ fiveBoundAt3_6Wires72_1

def fiveBoundAt3_6Fix73 : List (ℕ × Bool) := (fiveBoundAt3_6Wires72.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix72

def fiveBoundAt3_6Wires73_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (769, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1153, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1281, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveBoundAt3_6Wires73 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires73_0

def fiveBoundAt3_6Fix74 : List (ℕ × Bool) := (fiveBoundAt3_6Wires73.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix73

def fiveBoundAt3_6Fix75 : List (ℕ × Bool) := (385,true) :: fiveBoundAt3_6Fix73

def fiveBoundAt3_6Fix76 : List (ℕ × Bool) := (138,true) :: fiveBoundAt3_6Fix72

def fiveBoundAt3_6Fix77 : List (ℕ × Bool) := (162,true) :: fiveBoundAt3_6Fix71

def fiveBoundAt3_6Fix78 : List (ℕ × Bool) := (416,true) :: fiveBoundAt3_6Fix70

def fiveBoundAt3_6Fix79 : List (ℕ × Bool) := (386,true) :: fiveBoundAt3_6Fix69

def fiveBoundAt3_6Fix80 : List (ℕ × Bool) := (225,true) :: fiveBoundAt3_6Fix68

def fiveBoundAt3_6Wires80_0 : List (ℕ × MaskRewire 11) := [
  (266, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (268, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (522, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (524, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1034, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires80 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires80_0

def fiveBoundAt3_6Fix81 : List (ℕ × Bool) := (fiveBoundAt3_6Wires80.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix80

def fiveBoundAt3_6Wires81_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (548, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10])]

def fiveBoundAt3_6Wires81_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires81 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires81_0 ++ fiveBoundAt3_6Wires81_1

def fiveBoundAt3_6Fix82 : List (ℕ × Bool) := (fiveBoundAt3_6Wires81.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix81

def fiveBoundAt3_6Wires82_0 : List (ℕ × MaskRewire 11) := [
  (770, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_6Wires82 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires82_0

def fiveBoundAt3_6Fix83 : List (ℕ × Bool) := (fiveBoundAt3_6Wires82.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix82

def fiveBoundAt3_6Wires83_0 : List (ℕ × MaskRewire 11) := [
  (289, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (577, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1089, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires83 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires83_0

def fiveBoundAt3_6Fix84 : List (ℕ × Bool) := (fiveBoundAt3_6Wires83.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix83

def fiveBoundAt3_6Wires84_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires84 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires84_0

def fiveBoundAt3_6Fix85 : List (ℕ × Bool) := (fiveBoundAt3_6Wires84.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix84

def fiveBoundAt3_6Wires85_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires85 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires85_0

def fiveBoundAt3_6Fix86 : List (ℕ × Bool) := (fiveBoundAt3_6Wires85.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix85

def fiveBoundAt3_6Wires86_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (644, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1156, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_6Wires86 : List (ℕ × MaskRewire 11) := fiveBoundAt3_6Wires86_0

def fiveBoundAt3_6Fix87 : List (ℕ × Bool) := (fiveBoundAt3_6Wires86.map (fun q => (q.1,false))) ++ fiveBoundAt3_6Fix86

def fiveBoundAt3_6Fix88 : List (ℕ × Bool) := (386,true) :: fiveBoundAt3_6Fix86

def fiveBoundAt3_6Fix89 : List (ℕ × Bool) := (259,true) :: fiveBoundAt3_6Fix85

def fiveBoundAt3_6Fix90 : List (ℕ × Bool) := (416,true) :: fiveBoundAt3_6Fix84

def fiveBoundAt3_6Fix91 : List (ℕ × Bool) := (289,true) :: fiveBoundAt3_6Fix83

def fiveBoundAt3_6Fix92 : List (ℕ × Bool) := (770,true) :: fiveBoundAt3_6Fix82

def fiveBoundAt3_6Fix93 : List (ℕ × Bool) := (290,true) :: fiveBoundAt3_6Fix81

def fiveBoundAt3_6Fix94 : List (ℕ × Bool) := (266,true) :: fiveBoundAt3_6Fix80

end UnionClosedBoundary.FiniteMask
