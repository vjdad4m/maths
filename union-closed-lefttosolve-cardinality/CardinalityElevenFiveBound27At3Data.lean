import CardinalityElevenFiveCubePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveBoundAt3_27Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveBoundAt3_27Slots_ok : binaryLPSlots 11 fiveCubeShape fiveBoundAt3_27Slots := by decide +kernel

def fiveBoundAt3_27Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,true), (2037,true), (2038,true), (2040,false), (2041,true), (2042,true), (2044,true)]

def fiveBoundAt3_27Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveBoundAt3_27Wires0_1 : List (ℕ × MaskRewire 11) := [
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (292, [1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (322, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10])]

def fiveBoundAt3_27Wires0_2 : List (ℕ × MaskRewire 11) := [
  (324, [1, 2, 0, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (388, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (546, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (548, [1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_27Wires0_3 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (578, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (580, [1, 2, 0, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (642, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (644, [1, 2, 0, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10])]

def fiveBoundAt3_27Wires0_4 : List (ℕ × MaskRewire 11) := [
  (770, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (772, [1, 2, 0, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1058, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1060, [1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1090, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6])]

def fiveBoundAt3_27Wires0_5 : List (ℕ × MaskRewire 11) := [
  (1092, [1, 2, 0, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1154, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1156, [1, 2, 0, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1282, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1284, [1, 2, 0, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_27Wires0_6 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1538, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1540, [1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_27Wires0 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires0_0 ++ fiveBoundAt3_27Wires0_1 ++ fiveBoundAt3_27Wires0_2 ++ fiveBoundAt3_27Wires0_3 ++ fiveBoundAt3_27Wires0_4 ++ fiveBoundAt3_27Wires0_5 ++ fiveBoundAt3_27Wires0_6

def fiveBoundAt3_27Fix1 : List (ℕ × Bool) := (fiveBoundAt3_27Wires0.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix0

def fiveBoundAt3_27Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (226, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (228, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (354, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (356, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveBoundAt3_27Wires1_1 : List (ℕ × MaskRewire 11) := [
  (418, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (420, [1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (450, [1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (452, [1, 2, 0, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (610, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10])]

def fiveBoundAt3_27Wires1_2 : List (ℕ × MaskRewire 11) := [
  (612, [1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (674, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (676, [1, 2, 0, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (706, [1, 0, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (708, [1, 2, 0, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_27Wires1_3 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (802, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (804, [1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (834, [1, 0, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (836, [1, 2, 0, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10])]

def fiveBoundAt3_27Wires1_4 : List (ℕ × MaskRewire 11) := [
  (898, [1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (900, [1, 2, 0, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1122, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1124, [1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1186, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7])]

def fiveBoundAt3_27Wires1_5 : List (ℕ × MaskRewire 11) := [
  (1188, [1, 2, 0, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1218, [1, 0, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1220, [1, 2, 0, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1314, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1316, [1, 2, 0, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_27Wires1_6 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1346, [1, 0, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1348, [1, 2, 0, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1410, [1, 0, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1412, [1, 2, 0, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def fiveBoundAt3_27Wires1_7 : List (ℕ × MaskRewire 11) := [
  (1570, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1572, [1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1602, [1, 0, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1604, [1, 2, 0, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1666, [1, 0, 2, 3, 4, 8, 9, 5, 10, 6, 7])]

def fiveBoundAt3_27Wires1_8 : List (ℕ × MaskRewire 11) := [
  (1668, [1, 2, 0, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1794, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1796, [1, 2, 0, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_27Wires1 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires1_0 ++ fiveBoundAt3_27Wires1_1 ++ fiveBoundAt3_27Wires1_2 ++ fiveBoundAt3_27Wires1_3 ++ fiveBoundAt3_27Wires1_4 ++ fiveBoundAt3_27Wires1_5 ++ fiveBoundAt3_27Wires1_6 ++ fiveBoundAt3_27Wires1_7 ++ fiveBoundAt3_27Wires1_8

def fiveBoundAt3_27Fix2 : List (ℕ × Bool) := (fiveBoundAt3_27Wires1.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix1

def fiveBoundAt3_27Wires2_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (42, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (74, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76, [1, 2, 0, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires2_1 : List (ℕ × MaskRewire 11) := [
  (138, [1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (140, [1, 2, 0, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (266, [1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (268, [1, 2, 0, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (522, [1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10])]

def fiveBoundAt3_27Wires2_2 : List (ℕ × MaskRewire 11) := [
  (524, [1, 2, 0, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1034, [1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1036, [1, 2, 0, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_27Wires2 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires2_0 ++ fiveBoundAt3_27Wires2_1 ++ fiveBoundAt3_27Wires2_2

def fiveBoundAt3_27Fix3 : List (ℕ × Bool) := (fiveBoundAt3_27Wires2.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix2

def fiveBoundAt3_27Wires3_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires3_1 : List (ℕ × MaskRewire 11) := [
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (261, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (262, [2, 0, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (517, [0, 2, 1, 3, 4, 6, 7, 8, 9, 5, 10])]

def fiveBoundAt3_27Wires3_2 : List (ℕ × MaskRewire 11) := [
  (518, [2, 0, 1, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1029, [0, 2, 1, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1030, [2, 0, 1, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_27Wires3 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires3_0 ++ fiveBoundAt3_27Wires3_1 ++ fiveBoundAt3_27Wires3_2

def fiveBoundAt3_27Fix4 : List (ℕ × Bool) := (fiveBoundAt3_27Wires3.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix3

def fiveBoundAt3_27Wires4_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_27Wires4_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_27Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_27Wires4 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires4_0 ++ fiveBoundAt3_27Wires4_1 ++ fiveBoundAt3_27Wires4_2

def fiveBoundAt3_27Fix5 : List (ℕ × Bool) := (fiveBoundAt3_27Wires4.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix4

def fiveBoundAt3_27Wires5_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_27Wires5 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires5_0

def fiveBoundAt3_27Fix6 : List (ℕ × Bool) := (fiveBoundAt3_27Wires5.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix5

def fiveBoundAt3_27Wires6_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_27Wires6 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires6_0

def fiveBoundAt3_27Fix7 : List (ℕ × Bool) := (fiveBoundAt3_27Wires6.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix6

def fiveBoundAt3_27Wires7_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (101, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (102, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (165, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (166, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveBoundAt3_27Wires7_1 : List (ℕ × MaskRewire 11) := [
  (197, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (198, [2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (293, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (294, [2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (325, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10])]

def fiveBoundAt3_27Wires7_2 : List (ℕ × MaskRewire 11) := [
  (326, [2, 0, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (389, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (390, [2, 0, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (549, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (550, [2, 0, 1, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_27Wires7_3 : List (ℕ × MaskRewire 11) := [
  (579, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (581, [0, 2, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (582, [2, 0, 1, 3, 4, 7, 5, 8, 9, 6, 10]),
  (643, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (645, [0, 2, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (646, [2, 0, 1, 3, 4, 7, 8, 5, 9, 6, 10]),
  (771, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10])]

def fiveBoundAt3_27Wires7_4 : List (ℕ × MaskRewire 11) := [
  (773, [0, 2, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (774, [2, 0, 1, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1061, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1062, [2, 0, 1, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1091, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1093, [0, 2, 1, 3, 4, 7, 5, 8, 9, 10, 6])]

def fiveBoundAt3_27Wires7_5 : List (ℕ × MaskRewire 11) := [
  (1094, [2, 0, 1, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1155, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1157, [0, 2, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1158, [2, 0, 1, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1283, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1285, [0, 2, 1, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1286, [2, 0, 1, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_27Wires7_6 : List (ℕ × MaskRewire 11) := [
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1541, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1542, [2, 0, 1, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_27Wires7 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires7_0 ++ fiveBoundAt3_27Wires7_1 ++ fiveBoundAt3_27Wires7_2 ++ fiveBoundAt3_27Wires7_3 ++ fiveBoundAt3_27Wires7_4 ++ fiveBoundAt3_27Wires7_5 ++ fiveBoundAt3_27Wires7_6

def fiveBoundAt3_27Fix8 : List (ℕ × Bool) := (fiveBoundAt3_27Wires7.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix7

def fiveBoundAt3_27Wires8_0 : List (ℕ × MaskRewire 11) := [
  (105, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (106, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (108, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (169, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (170, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (172, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (201, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveBoundAt3_27Wires8_1 : List (ℕ × MaskRewire 11) := [
  (202, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (204, [1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10]),
  (297, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (298, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (300, [1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10]),
  (329, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (330, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10])]

def fiveBoundAt3_27Wires8_2 : List (ℕ × MaskRewire 11) := [
  (332, [1, 2, 0, 3, 4, 7, 5, 8, 6, 9, 10]),
  (393, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (394, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (396, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (553, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (554, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (556, [1, 2, 0, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_27Wires8_3 : List (ℕ × MaskRewire 11) := [
  (585, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (586, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (588, [1, 2, 0, 3, 4, 7, 5, 8, 9, 6, 10]),
  (649, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (650, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (652, [1, 2, 0, 3, 4, 7, 8, 5, 9, 6, 10]),
  (777, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10])]

def fiveBoundAt3_27Wires8_4 : List (ℕ × MaskRewire 11) := [
  (778, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (780, [1, 2, 0, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1065, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1066, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1068, [1, 2, 0, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1097, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1098, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6])]

def fiveBoundAt3_27Wires8_5 : List (ℕ × MaskRewire 11) := [
  (1100, [1, 2, 0, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1161, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1162, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1164, [1, 2, 0, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1289, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1290, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1292, [1, 2, 0, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_27Wires8_6 : List (ℕ × MaskRewire 11) := [
  (1545, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1546, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1548, [1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_27Wires8 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires8_0 ++ fiveBoundAt3_27Wires8_1 ++ fiveBoundAt3_27Wires8_2 ++ fiveBoundAt3_27Wires8_3 ++ fiveBoundAt3_27Wires8_4 ++ fiveBoundAt3_27Wires8_5 ++ fiveBoundAt3_27Wires8_6

def fiveBoundAt3_27Fix9 : List (ℕ × Bool) := (fiveBoundAt3_27Wires8.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix8

def fiveBoundAt3_27Fix10 : List (ℕ × Bool) := (105,true) :: fiveBoundAt3_27Fix8

def fiveBoundAt3_27Fix11 : List (ℕ × Bool) := (99,true) :: fiveBoundAt3_27Fix7

def fiveBoundAt3_27Fix12 : List (ℕ × Bool) := (7,true) :: fiveBoundAt3_27Fix6

def fiveBoundAt3_27Fix13 : List (ℕ × Bool) := (11,true) :: fiveBoundAt3_27Fix5

def fiveBoundAt3_27Fix14 : List (ℕ × Bool) := (224,true) :: fiveBoundAt3_27Fix4

def fiveBoundAt3_27Fix15 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_27Fix3

def fiveBoundAt3_27Fix16 : List (ℕ × Bool) := (41,true) :: fiveBoundAt3_27Fix2

def fiveBoundAt3_27Fix17 : List (ℕ × Bool) := (225,true) :: fiveBoundAt3_27Fix1

def fiveBoundAt3_27Wires17_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_27Wires17_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveBoundAt3_27Wires17 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires17_0 ++ fiveBoundAt3_27Wires17_1

def fiveBoundAt3_27Fix18 : List (ℕ × Bool) := (fiveBoundAt3_27Wires17.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix17

def fiveBoundAt3_27Wires18_0 : List (ℕ × MaskRewire 11) := [
  (42, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (44, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (76, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (138, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (140, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires18 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires18_0

def fiveBoundAt3_27Fix19 : List (ℕ × Bool) := (fiveBoundAt3_27Wires18.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix18

def fiveBoundAt3_27Wires19_0 : List (ℕ × MaskRewire 11) := [
  (266, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (268, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (522, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (524, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1034, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1036, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires19 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires19_0

def fiveBoundAt3_27Fix20 : List (ℕ × Bool) := (fiveBoundAt3_27Wires19.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix19

def fiveBoundAt3_27Wires20_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires20 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires20_0

def fiveBoundAt3_27Fix21 : List (ℕ × Bool) := (fiveBoundAt3_27Wires20.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix20

def fiveBoundAt3_27Wires21_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires21_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveBoundAt3_27Wires21 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires21_0 ++ fiveBoundAt3_27Wires21_1

def fiveBoundAt3_27Fix22 : List (ℕ × Bool) := (fiveBoundAt3_27Wires21.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix21

def fiveBoundAt3_27Wires22_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires22 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires22_0

def fiveBoundAt3_27Fix23 : List (ℕ × Bool) := (fiveBoundAt3_27Wires22.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix22

def fiveBoundAt3_27Wires23_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires23 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires23_0

def fiveBoundAt3_27Fix24 : List (ℕ × Bool) := (fiveBoundAt3_27Wires23.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix23

def fiveBoundAt3_27Wires24_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_27Wires24 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires24_0

def fiveBoundAt3_27Fix25 : List (ℕ × Bool) := (fiveBoundAt3_27Wires24.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix24

def fiveBoundAt3_27Fix26 : List (ℕ × Bool) := (41,true) :: fiveBoundAt3_27Fix24

def fiveBoundAt3_27Fix27 : List (ℕ × Bool) := (38,true) :: fiveBoundAt3_27Fix23

def fiveBoundAt3_27Fix28 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_27Fix22

def fiveBoundAt3_27Fix29 : List (ℕ × Bool) := (352,true) :: fiveBoundAt3_27Fix21

def fiveBoundAt3_27Fix30 : List (ℕ × Bool) := (259,true) :: fiveBoundAt3_27Fix20

def fiveBoundAt3_27Fix31 : List (ℕ × Bool) := (266,true) :: fiveBoundAt3_27Fix19

def fiveBoundAt3_27Fix32 : List (ℕ × Bool) := (42,true) :: fiveBoundAt3_27Fix18

def fiveBoundAt3_27Fix33 : List (ℕ × Bool) := (800,true) :: fiveBoundAt3_27Fix17

def fiveBoundAt3_27Fix34 : List (ℕ × Bool) := (97,true) :: fiveBoundAt3_27Fix0

def fiveBoundAt3_27Wires34_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_27Wires34 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires34_0

def fiveBoundAt3_27Fix35 : List (ℕ × Bool) := (fiveBoundAt3_27Wires34.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix34

def fiveBoundAt3_27Wires35_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (644, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (770, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires35_1 : List (ℕ × MaskRewire 11) := [
  (1156, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveBoundAt3_27Wires35 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires35_0 ++ fiveBoundAt3_27Wires35_1

def fiveBoundAt3_27Fix36 : List (ℕ × Bool) := (fiveBoundAt3_27Wires35.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix35

def fiveBoundAt3_27Wires36_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10])]

def fiveBoundAt3_27Wires36_1 : List (ℕ × MaskRewire 11) := [
  (324, [0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (548, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (580, [0, 2, 1, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_27Wires36_2 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveBoundAt3_27Wires36 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires36_0 ++ fiveBoundAt3_27Wires36_1 ++ fiveBoundAt3_27Wires36_2

def fiveBoundAt3_27Fix37 : List (ℕ × Bool) := (fiveBoundAt3_27Wires36.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix36

def fiveBoundAt3_27Wires37_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires37_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveBoundAt3_27Wires37 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires37_0 ++ fiveBoundAt3_27Wires37_1

def fiveBoundAt3_27Fix38 : List (ℕ × Bool) := (fiveBoundAt3_27Wires37.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix37

def fiveBoundAt3_27Fix39 : List (ℕ × Bool) := (416,true) :: fiveBoundAt3_27Fix37

def fiveBoundAt3_27Fix40 : List (ℕ × Bool) := (162,true) :: fiveBoundAt3_27Fix36

def fiveBoundAt3_27Fix41 : List (ℕ × Bool) := (386,true) :: fiveBoundAt3_27Fix35

def fiveBoundAt3_27Fix42 : List (ℕ × Bool) := (225,true) :: fiveBoundAt3_27Fix34

def fiveBoundAt3_27Wires42_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (292, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (324, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (548, [0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10])]

def fiveBoundAt3_27Wires42_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 2, 1, 3, 4, 6, 5, 7, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1060, [0, 2, 1, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1092, [0, 2, 1, 3, 4, 6, 5, 7, 9, 10, 8])]

def fiveBoundAt3_27Wires42 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires42_0 ++ fiveBoundAt3_27Wires42_1

def fiveBoundAt3_27Fix43 : List (ℕ × Bool) := (fiveBoundAt3_27Wires42.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix42

def fiveBoundAt3_27Wires43_0 : List (ℕ × MaskRewire 11) := [
  (770, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (772, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1284, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9]),
  (1540, [0, 2, 1, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_27Wires43 : List (ℕ × MaskRewire 11) := fiveBoundAt3_27Wires43_0

def fiveBoundAt3_27Fix44 : List (ℕ × Bool) := (fiveBoundAt3_27Wires43.map (fun q => (q.1,false))) ++ fiveBoundAt3_27Fix43

def fiveBoundAt3_27Fix45 : List (ℕ × Bool) := (770,true) :: fiveBoundAt3_27Fix43

def fiveBoundAt3_27Fix46 : List (ℕ × Bool) := (290,true) :: fiveBoundAt3_27Fix42

end UnionClosedBoundary.FiniteMask
