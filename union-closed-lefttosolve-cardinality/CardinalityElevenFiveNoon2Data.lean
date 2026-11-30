import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon2Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveNoon2Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon2Slots := by decide +kernel

def fiveNoon2Fix0 : List (ℕ × Bool) := [(2032,false), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,false), (2040,false), (2041,false), (2042,false), (2044,false)]

def fiveNoon2Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon2Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon2Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon2Wires0 : List (ℕ × MaskRewire 11) := fiveNoon2Wires0_0 ++ fiveNoon2Wires0_1 ++ fiveNoon2Wires0_2

def fiveNoon2Fix1 : List (ℕ × Bool) := (fiveNoon2Wires0.map (fun q => (q.1,false))) ++ fiveNoon2Fix0

def fiveNoon2Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon2Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon2Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon2Wires1 : List (ℕ × MaskRewire 11) := fiveNoon2Wires1_0 ++ fiveNoon2Wires1_1 ++ fiveNoon2Wires1_2

def fiveNoon2Fix2 : List (ℕ × Bool) := (fiveNoon2Wires1.map (fun q => (q.1,false))) ++ fiveNoon2Fix1

def fiveNoon2Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon2Wires2_1 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon2Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon2Wires2 : List (ℕ × MaskRewire 11) := fiveNoon2Wires2_0 ++ fiveNoon2Wires2_1 ++ fiveNoon2Wires2_2

def fiveNoon2Fix3 : List (ℕ × Bool) := (fiveNoon2Wires2.map (fun q => (q.1,false))) ++ fiveNoon2Fix2

def fiveNoon2Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon2Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon2Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon2Wires3 : List (ℕ × MaskRewire 11) := fiveNoon2Wires3_0 ++ fiveNoon2Wires3_1 ++ fiveNoon2Wires3_2

def fiveNoon2Fix4 : List (ℕ × Bool) := (fiveNoon2Wires3.map (fun q => (q.1,false))) ++ fiveNoon2Fix3

def fiveNoon2Wires4_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon2Wires4_1 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon2Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon2Wires4 : List (ℕ × MaskRewire 11) := fiveNoon2Wires4_0 ++ fiveNoon2Wires4_1 ++ fiveNoon2Wires4_2

def fiveNoon2Fix5 : List (ℕ × Bool) := (fiveNoon2Wires4.map (fun q => (q.1,false))) ++ fiveNoon2Fix4

def fiveNoon2Wires5_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon2Wires5 : List (ℕ × MaskRewire 11) := fiveNoon2Wires5_0

def fiveNoon2Fix6 : List (ℕ × Bool) := (fiveNoon2Wires5.map (fun q => (q.1,false))) ++ fiveNoon2Fix5

def fiveNoon2Wires6_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon2Wires6 : List (ℕ × MaskRewire 11) := fiveNoon2Wires6_0

def fiveNoon2Fix7 : List (ℕ × Bool) := (fiveNoon2Wires6.map (fun q => (q.1,false))) ++ fiveNoon2Fix6

def fiveNoon2Wires7_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (524, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1036, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon2Wires7 : List (ℕ × MaskRewire 11) := fiveNoon2Wires7_0

def fiveNoon2Fix8 : List (ℕ × Bool) := (fiveNoon2Wires7.map (fun q => (q.1,false))) ++ fiveNoon2Fix7

def fiveNoon2Wires8_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon2Wires8 : List (ℕ × MaskRewire 11) := fiveNoon2Wires8_0

def fiveNoon2Fix9 : List (ℕ × Bool) := (fiveNoon2Wires8.map (fun q => (q.1,false))) ++ fiveNoon2Fix8

def fiveNoon2Wires9_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon2Wires9 : List (ℕ × MaskRewire 11) := fiveNoon2Wires9_0

def fiveNoon2Fix10 : List (ℕ × Bool) := (fiveNoon2Wires9.map (fun q => (q.1,false))) ++ fiveNoon2Fix9

def fiveNoon2Wires10_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon2Wires10 : List (ℕ × MaskRewire 11) := fiveNoon2Wires10_0

def fiveNoon2Fix11 : List (ℕ × Bool) := (fiveNoon2Wires10.map (fun q => (q.1,false))) ++ fiveNoon2Fix10

def fiveNoon2Wires11_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon2Wires11 : List (ℕ × MaskRewire 11) := fiveNoon2Wires11_0

def fiveNoon2Fix12 : List (ℕ × Bool) := (fiveNoon2Wires11.map (fun q => (q.1,false))) ++ fiveNoon2Fix11

def fiveNoon2Wires12_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon2Wires12_1 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon2Wires12_2 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon2Wires12 : List (ℕ × MaskRewire 11) := fiveNoon2Wires12_0 ++ fiveNoon2Wires12_1 ++ fiveNoon2Wires12_2

def fiveNoon2Fix13 : List (ℕ × Bool) := (fiveNoon2Wires12.map (fun q => (q.1,false))) ++ fiveNoon2Fix12

def fiveNoon2Wires13_0 : List (ℕ × MaskRewire 11) := [
  (236, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (364, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (428, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (460, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (620, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (684, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (716, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon2Wires13_1 : List (ℕ × MaskRewire 11) := [
  (812, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (844, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (908, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1132, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1196, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1228, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1324, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon2Wires13_2 : List (ℕ × MaskRewire 11) := [
  (1356, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1420, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1580, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1612, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1676, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1804, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon2Wires13 : List (ℕ × MaskRewire 11) := fiveNoon2Wires13_0 ++ fiveNoon2Wires13_1 ++ fiveNoon2Wires13_2

def fiveNoon2Fix14 : List (ℕ × Bool) := (fiveNoon2Wires13.map (fun q => (q.1,false))) ++ fiveNoon2Fix13

def fiveNoon2Wires14_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon2Wires14_1 : List (ℕ × MaskRewire 11) := [
  (579, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (643, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (771, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1091, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1155, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1283, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon2Wires14_2 : List (ℕ × MaskRewire 11) := [
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon2Wires14 : List (ℕ × MaskRewire 11) := fiveNoon2Wires14_0 ++ fiveNoon2Wires14_1 ++ fiveNoon2Wires14_2

def fiveNoon2Fix15 : List (ℕ × Bool) := (fiveNoon2Wires14.map (fun q => (q.1,false))) ++ fiveNoon2Fix14

def fiveNoon2Fix16 : List (ℕ × Bool) := (99,true) :: fiveNoon2Fix14

def fiveNoon2Fix17 : List (ℕ × Bool) := (236,true) :: fiveNoon2Fix13

def fiveNoon2Fix18 : List (ℕ × Bool) := (226,true) :: fiveNoon2Fix12

def fiveNoon2Fix19 : List (ℕ × Bool) := (14,true) :: fiveNoon2Fix11

def fiveNoon2Fix20 : List (ℕ × Bool) := (13,true) :: fiveNoon2Fix10

def fiveNoon2Fix21 : List (ℕ × Bool) := (11,true) :: fiveNoon2Fix9

def fiveNoon2Fix22 : List (ℕ × Bool) := (7,true) :: fiveNoon2Fix8

def fiveNoon2Fix23 : List (ℕ × Bool) := (44,true) :: fiveNoon2Fix7

def fiveNoon2Fix24 : List (ℕ × Bool) := (37,true) :: fiveNoon2Fix6

def fiveNoon2Fix25 : List (ℕ × Bool) := (35,true) :: fiveNoon2Fix5

def fiveNoon2Fix26 : List (ℕ × Bool) := (98,true) :: fiveNoon2Fix4

def fiveNoon2Fix27 : List (ℕ × Bool) := (224,true) :: fiveNoon2Fix3

def fiveNoon2Fix28 : List (ℕ × Bool) := (109,true) :: fiveNoon2Fix2

def fiveNoon2Wires28_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon2Wires28_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon2Wires28 : List (ℕ × MaskRewire 11) := fiveNoon2Wires28_0 ++ fiveNoon2Wires28_1

def fiveNoon2Fix29 : List (ℕ × Bool) := (fiveNoon2Wires28.map (fun q => (q.1,false))) ++ fiveNoon2Fix28

def fiveNoon2Wires29_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon2Wires29_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon2Wires29 : List (ℕ × MaskRewire 11) := fiveNoon2Wires29_0 ++ fiveNoon2Wires29_1

def fiveNoon2Fix30 : List (ℕ × Bool) := (fiveNoon2Wires29.map (fun q => (q.1,false))) ++ fiveNoon2Fix29

def fiveNoon2Wires30_0 : List (ℕ × MaskRewire 11) := [
  (386, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (642, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (770, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1154, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1282, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1538, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveNoon2Wires30 : List (ℕ × MaskRewire 11) := fiveNoon2Wires30_0

def fiveNoon2Fix31 : List (ℕ × Bool) := (fiveNoon2Wires30.map (fun q => (q.1,false))) ++ fiveNoon2Fix30

def fiveNoon2Fix32 : List (ℕ × Bool) := (386,true) :: fiveNoon2Fix30

def fiveNoon2Fix33 : List (ℕ × Bool) := (162,true) :: fiveNoon2Fix29

def fiveNoon2Fix34 : List (ℕ × Bool) := (416,true) :: fiveNoon2Fix28

def fiveNoon2Fix35 : List (ℕ × Bool) := (225,true) :: fiveNoon2Fix1

def fiveNoon2Wires35_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon2Wires35 : List (ℕ × MaskRewire 11) := fiveNoon2Wires35_0

def fiveNoon2Fix36 : List (ℕ × Bool) := (fiveNoon2Wires35.map (fun q => (q.1,false))) ++ fiveNoon2Fix35

def fiveNoon2Wires36_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon2Wires36_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon2Wires36 : List (ℕ × MaskRewire 11) := fiveNoon2Wires36_0 ++ fiveNoon2Wires36_1

def fiveNoon2Fix37 : List (ℕ × Bool) := (fiveNoon2Wires36.map (fun q => (q.1,false))) ++ fiveNoon2Fix36

def fiveNoon2Wires37_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveNoon2Wires37_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveNoon2Wires37 : List (ℕ × MaskRewire 11) := fiveNoon2Wires37_0 ++ fiveNoon2Wires37_1

def fiveNoon2Fix38 : List (ℕ × Bool) := (fiveNoon2Wires37.map (fun q => (q.1,false))) ++ fiveNoon2Fix37

def fiveNoon2Wires38_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon2Wires38_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveNoon2Wires38 : List (ℕ × MaskRewire 11) := fiveNoon2Wires38_0 ++ fiveNoon2Wires38_1

def fiveNoon2Fix39 : List (ℕ × Bool) := (fiveNoon2Wires38.map (fun q => (q.1,false))) ++ fiveNoon2Fix38

def fiveNoon2Fix40 : List (ℕ × Bool) := (352,true) :: fiveNoon2Fix38

def fiveNoon2Fix41 : List (ℕ × Bool) := (800,true) :: fiveNoon2Fix37

def fiveNoon2Fix42 : List (ℕ × Bool) := (290,true) :: fiveNoon2Fix36

def fiveNoon2Fix43 : List (ℕ × Bool) := (109,true) :: fiveNoon2Fix35

def fiveNoon2Fix44 : List (ℕ × Bool) := (97,true) :: fiveNoon2Fix0

end UnionClosedBoundary.FiniteMask
