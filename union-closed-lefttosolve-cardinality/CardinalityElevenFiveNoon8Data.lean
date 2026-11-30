import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon8Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveNoon8Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon8Slots := by decide +kernel

def fiveNoon8Fix0 : List (ℕ × Bool) := [(2032,false), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,false), (2042,false), (2044,false)]

def fiveNoon8Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon8Wires0_1 : List (ℕ × MaskRewire 11) := [
  (290, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (322, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (546, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon8Wires0_2 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (578, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (642, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (770, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon8Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1058, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1090, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1154, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1282, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon8Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1538, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon8Wires0 : List (ℕ × MaskRewire 11) := fiveNoon8Wires0_0 ++ fiveNoon8Wires0_1 ++ fiveNoon8Wires0_2 ++ fiveNoon8Wires0_3 ++ fiveNoon8Wires0_4

def fiveNoon8Fix1 : List (ℕ × Bool) := (fiveNoon8Wires0.map (fun q => (q.1,false))) ++ fiveNoon8Fix0

def fiveNoon8Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (226, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (354, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (418, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveNoon8Wires1_1 : List (ℕ × MaskRewire 11) := [
  (450, [1, 0, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (610, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (674, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10]),
  (706, [1, 0, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon8Wires1_2 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (802, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (834, [1, 0, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (898, [1, 0, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon8Wires1_3 : List (ℕ × MaskRewire 11) := [
  (1122, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1186, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1218, [1, 0, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1314, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon8Wires1_4 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1346, [1, 0, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1410, [1, 0, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1570, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7])]

def fiveNoon8Wires1_5 : List (ℕ × MaskRewire 11) := [
  (1602, [1, 0, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1666, [1, 0, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1794, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon8Wires1 : List (ℕ × MaskRewire 11) := fiveNoon8Wires1_0 ++ fiveNoon8Wires1_1 ++ fiveNoon8Wires1_2 ++ fiveNoon8Wires1_3 ++ fiveNoon8Wires1_4 ++ fiveNoon8Wires1_5

def fiveNoon8Fix2 : List (ℕ × Bool) := (fiveNoon8Wires1.map (fun q => (q.1,false))) ++ fiveNoon8Fix1

def fiveNoon8Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (110, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (174, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (206, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon8Wires2_1 : List (ℕ × MaskRewire 11) := [
  (302, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (334, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (398, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (558, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon8Wires2_2 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (590, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (654, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (782, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon8Wires2_3 : List (ℕ × MaskRewire 11) := [
  (1070, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1102, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1166, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1294, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon8Wires2_4 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1550, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon8Wires2 : List (ℕ × MaskRewire 11) := fiveNoon8Wires2_0 ++ fiveNoon8Wires2_1 ++ fiveNoon8Wires2_2 ++ fiveNoon8Wires2_3 ++ fiveNoon8Wires2_4

def fiveNoon8Fix3 : List (ℕ × Bool) := (fiveNoon8Wires2.map (fun q => (q.1,false))) ++ fiveNoon8Fix2

def fiveNoon8Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon8Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon8Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon8Wires3 : List (ℕ × MaskRewire 11) := fiveNoon8Wires3_0 ++ fiveNoon8Wires3_1 ++ fiveNoon8Wires3_2

def fiveNoon8Fix4 : List (ℕ × Bool) := (fiveNoon8Wires3.map (fun q => (q.1,false))) ++ fiveNoon8Fix3

def fiveNoon8Wires4_0 : List (ℕ × MaskRewire 11) := [
  (100, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (324, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (388, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon8Wires4_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (644, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (772, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1092, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1156, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1284, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon8Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1540, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon8Wires4 : List (ℕ × MaskRewire 11) := fiveNoon8Wires4_0 ++ fiveNoon8Wires4_1 ++ fiveNoon8Wires4_2

def fiveNoon8Fix5 : List (ℕ × Bool) := (fiveNoon8Wires4.map (fun q => (q.1,false))) ++ fiveNoon8Fix4

def fiveNoon8Wires5_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [1, 0, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (134, [1, 0, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveNoon8Wires5_1 : List (ℕ × MaskRewire 11) := [
  (262, [1, 0, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (518, [1, 0, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5]),
  (1030, [1, 0, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon8Wires5 : List (ℕ × MaskRewire 11) := fiveNoon8Wires5_0 ++ fiveNoon8Wires5_1

def fiveNoon8Fix6 : List (ℕ × Bool) := (fiveNoon8Wires5.map (fun q => (q.1,false))) ++ fiveNoon8Fix5

def fiveNoon8Wires6_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon8Wires6 : List (ℕ × MaskRewire 11) := fiveNoon8Wires6_0

def fiveNoon8Fix7 : List (ℕ × Bool) := (fiveNoon8Wires6.map (fun q => (q.1,false))) ++ fiveNoon8Fix6

def fiveNoon8Wires7_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (524, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1036, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon8Wires7 : List (ℕ × MaskRewire 11) := fiveNoon8Wires7_0

def fiveNoon8Fix8 : List (ℕ × Bool) := (fiveNoon8Wires7.map (fun q => (q.1,false))) ++ fiveNoon8Fix7

def fiveNoon8Wires8_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon8Wires8 : List (ℕ × MaskRewire 11) := fiveNoon8Wires8_0

def fiveNoon8Fix9 : List (ℕ × Bool) := (fiveNoon8Wires8.map (fun q => (q.1,false))) ++ fiveNoon8Fix8

def fiveNoon8Wires9_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon8Wires9 : List (ℕ × MaskRewire 11) := fiveNoon8Wires9_0

def fiveNoon8Fix10 : List (ℕ × Bool) := (fiveNoon8Wires9.map (fun q => (q.1,false))) ++ fiveNoon8Fix9

def fiveNoon8Wires10_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon8Wires10 : List (ℕ × MaskRewire 11) := fiveNoon8Wires10_0

def fiveNoon8Fix11 : List (ℕ × Bool) := (fiveNoon8Wires10.map (fun q => (q.1,false))) ++ fiveNoon8Fix10

def fiveNoon8Wires11_0 : List (ℕ × MaskRewire 11) := [
  (101, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (102, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (165, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (166, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (197, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (198, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (293, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveNoon8Wires11_1 : List (ℕ × MaskRewire 11) := [
  (294, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (325, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (326, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (389, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (390, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (549, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (550, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon8Wires11_2 : List (ℕ × MaskRewire 11) := [
  (581, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (582, [1, 0, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (645, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (646, [1, 0, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (773, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (774, [1, 0, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1061, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6])]

def fiveNoon8Wires11_3 : List (ℕ × MaskRewire 11) := [
  (1062, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1093, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1094, [1, 0, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1157, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1158, [1, 0, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1285, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6]),
  (1286, [1, 0, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon8Wires11_4 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1542, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon8Wires11 : List (ℕ × MaskRewire 11) := fiveNoon8Wires11_0 ++ fiveNoon8Wires11_1 ++ fiveNoon8Wires11_2 ++ fiveNoon8Wires11_3 ++ fiveNoon8Wires11_4

def fiveNoon8Fix12 : List (ℕ × Bool) := (fiveNoon8Wires11.map (fun q => (q.1,false))) ++ fiveNoon8Fix11

def fiveNoon8Wires12_0 : List (ℕ × MaskRewire 11) := [
  (228, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (356, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (420, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (452, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (612, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (676, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (708, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon8Wires12_1 : List (ℕ × MaskRewire 11) := [
  (804, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (836, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (900, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1124, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1188, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1220, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1316, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon8Wires12_2 : List (ℕ × MaskRewire 11) := [
  (1348, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1412, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1572, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1604, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1668, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1796, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon8Wires12 : List (ℕ × MaskRewire 11) := fiveNoon8Wires12_0 ++ fiveNoon8Wires12_1 ++ fiveNoon8Wires12_2

def fiveNoon8Fix13 : List (ℕ × Bool) := (fiveNoon8Wires12.map (fun q => (q.1,false))) ++ fiveNoon8Fix12

def fiveNoon8Fix14 : List (ℕ × Bool) := (228,true) :: fiveNoon8Fix12

def fiveNoon8Fix15 : List (ℕ × Bool) := (101,true) :: fiveNoon8Fix11

def fiveNoon8Fix16 : List (ℕ × Bool) := (11,true) :: fiveNoon8Fix10

def fiveNoon8Fix17 : List (ℕ × Bool) := (7,true) :: fiveNoon8Fix9

def fiveNoon8Fix18 : List (ℕ × Bool) := (13,true) :: fiveNoon8Fix8

def fiveNoon8Fix19 : List (ℕ × Bool) := (44,true) :: fiveNoon8Fix7

def fiveNoon8Fix20 : List (ℕ × Bool) := (35,true) :: fiveNoon8Fix6

def fiveNoon8Fix21 : List (ℕ × Bool) := (37,true) :: fiveNoon8Fix5

def fiveNoon8Fix22 : List (ℕ × Bool) := (100,true) :: fiveNoon8Fix4

def fiveNoon8Fix23 : List (ℕ × Bool) := (224,true) :: fiveNoon8Fix3

def fiveNoon8Fix24 : List (ℕ × Bool) := (109,true) :: fiveNoon8Fix2

def fiveNoon8Wires24_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon8Wires24_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon8Wires24 : List (ℕ × MaskRewire 11) := fiveNoon8Wires24_0 ++ fiveNoon8Wires24_1

def fiveNoon8Fix25 : List (ℕ × Bool) := (fiveNoon8Wires24.map (fun q => (q.1,false))) ++ fiveNoon8Fix24

def fiveNoon8Fix26 : List (ℕ × Bool) := (416,true) :: fiveNoon8Fix24

def fiveNoon8Fix27 : List (ℕ × Bool) := (225,true) :: fiveNoon8Fix1

def fiveNoon8Wires27_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon8Wires27 : List (ℕ × MaskRewire 11) := fiveNoon8Wires27_0

def fiveNoon8Fix28 : List (ℕ × Bool) := (fiveNoon8Wires27.map (fun q => (q.1,false))) ++ fiveNoon8Fix27

def fiveNoon8Wires28_0 : List (ℕ × MaskRewire 11) := [
  (292, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (388, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (644, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon8Wires28_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1156, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon8Wires28 : List (ℕ × MaskRewire 11) := fiveNoon8Wires28_0 ++ fiveNoon8Wires28_1

def fiveNoon8Fix29 : List (ℕ × Bool) := (fiveNoon8Wires28.map (fun q => (q.1,false))) ++ fiveNoon8Fix28

def fiveNoon8Wires29_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon8Wires29_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveNoon8Wires29 : List (ℕ × MaskRewire 11) := fiveNoon8Wires29_0 ++ fiveNoon8Wires29_1

def fiveNoon8Fix30 : List (ℕ × Bool) := (fiveNoon8Wires29.map (fun q => (q.1,false))) ++ fiveNoon8Fix29

def fiveNoon8Wires30_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveNoon8Wires30_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveNoon8Wires30 : List (ℕ × MaskRewire 11) := fiveNoon8Wires30_0 ++ fiveNoon8Wires30_1

def fiveNoon8Fix31 : List (ℕ × Bool) := (fiveNoon8Wires30.map (fun q => (q.1,false))) ++ fiveNoon8Fix30

def fiveNoon8Fix32 : List (ℕ × Bool) := (800,true) :: fiveNoon8Fix30

def fiveNoon8Fix33 : List (ℕ × Bool) := (352,true) :: fiveNoon8Fix29

def fiveNoon8Fix34 : List (ℕ × Bool) := (292,true) :: fiveNoon8Fix28

def fiveNoon8Fix35 : List (ℕ × Bool) := (109,true) :: fiveNoon8Fix27

def fiveNoon8Fix36 : List (ℕ × Bool) := (97,true) :: fiveNoon8Fix0

def fiveNoon8Wires36_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon8Wires36 : List (ℕ × MaskRewire 11) := fiveNoon8Wires36_0

def fiveNoon8Fix37 : List (ℕ × Bool) := (fiveNoon8Wires36.map (fun q => (q.1,false))) ++ fiveNoon8Fix36

def fiveNoon8Wires37_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon8Wires37 : List (ℕ × MaskRewire 11) := fiveNoon8Wires37_0

def fiveNoon8Fix38 : List (ℕ × Bool) := (fiveNoon8Wires37.map (fun q => (q.1,false))) ++ fiveNoon8Fix37

def fiveNoon8Wires38_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon8Wires38_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon8Wires38 : List (ℕ × MaskRewire 11) := fiveNoon8Wires38_0 ++ fiveNoon8Wires38_1

def fiveNoon8Fix39 : List (ℕ × Bool) := (fiveNoon8Wires38.map (fun q => (q.1,false))) ++ fiveNoon8Fix38

def fiveNoon8Fix40 : List (ℕ × Bool) := (416,true) :: fiveNoon8Fix38

def fiveNoon8Fix41 : List (ℕ × Bool) := (109,true) :: fiveNoon8Fix37

def fiveNoon8Fix42 : List (ℕ × Bool) := (225,true) :: fiveNoon8Fix36

end UnionClosedBoundary.FiniteMask
