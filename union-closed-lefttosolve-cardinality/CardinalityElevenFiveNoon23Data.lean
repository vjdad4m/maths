import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveNoon23Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveNoon23Slots_ok : binaryLPSlots 11 fiveCubeShape fiveNoon23Slots := by decide +kernel

def fiveNoon23Fix0 : List (ℕ × Bool) := [(2032,true), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,false), (2040,false), (2041,false), (2042,false), (2044,true)]

def fiveNoon23Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon23Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon23Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon23Wires0 : List (ℕ × MaskRewire 11) := fiveNoon23Wires0_0 ++ fiveNoon23Wires0_1 ++ fiveNoon23Wires0_2

def fiveNoon23Fix1 : List (ℕ × Bool) := (fiveNoon23Wires0.map (fun q => (q.1,false))) ++ fiveNoon23Fix0

def fiveNoon23Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon23Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon23Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon23Wires1 : List (ℕ × MaskRewire 11) := fiveNoon23Wires1_0 ++ fiveNoon23Wires1_1 ++ fiveNoon23Wires1_2

def fiveNoon23Fix2 : List (ℕ × Bool) := (fiveNoon23Wires1.map (fun q => (q.1,false))) ++ fiveNoon23Fix1

def fiveNoon23Wires2_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (301, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (333, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (397, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (557, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon23Wires2_1 : List (ℕ × MaskRewire 11) := [
  (589, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (653, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (781, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1069, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1101, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1165, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1293, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon23Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1549, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon23Wires2 : List (ℕ × MaskRewire 11) := fiveNoon23Wires2_0 ++ fiveNoon23Wires2_1 ++ fiveNoon23Wires2_2

def fiveNoon23Fix3 : List (ℕ × Bool) := (fiveNoon23Wires2.map (fun q => (q.1,false))) ++ fiveNoon23Fix2

def fiveNoon23Wires3_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon23Wires3_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon23Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon23Wires3 : List (ℕ × MaskRewire 11) := fiveNoon23Wires3_0 ++ fiveNoon23Wires3_1 ++ fiveNoon23Wires3_2

def fiveNoon23Fix4 : List (ℕ × Bool) := (fiveNoon23Wires3.map (fun q => (q.1,false))) ++ fiveNoon23Fix3

def fiveNoon23Wires4_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveNoon23Wires4_1 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveNoon23Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveNoon23Wires4 : List (ℕ × MaskRewire 11) := fiveNoon23Wires4_0 ++ fiveNoon23Wires4_1 ++ fiveNoon23Wires4_2

def fiveNoon23Fix5 : List (ℕ × Bool) := (fiveNoon23Wires4.map (fun q => (q.1,false))) ++ fiveNoon23Fix4

def fiveNoon23Wires5_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon23Wires5 : List (ℕ × MaskRewire 11) := fiveNoon23Wires5_0

def fiveNoon23Fix6 : List (ℕ × Bool) := (fiveNoon23Wires5.map (fun q => (q.1,false))) ++ fiveNoon23Fix5

def fiveNoon23Wires6_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon23Wires6 : List (ℕ × MaskRewire 11) := fiveNoon23Wires6_0

def fiveNoon23Fix7 : List (ℕ × Bool) := (fiveNoon23Wires6.map (fun q => (q.1,false))) ++ fiveNoon23Fix6

def fiveNoon23Wires7_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (524, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1036, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveNoon23Wires7 : List (ℕ × MaskRewire 11) := fiveNoon23Wires7_0

def fiveNoon23Fix8 : List (ℕ × Bool) := (fiveNoon23Wires7.map (fun q => (q.1,false))) ++ fiveNoon23Fix7

def fiveNoon23Wires8_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon23Wires8 : List (ℕ × MaskRewire 11) := fiveNoon23Wires8_0

def fiveNoon23Fix9 : List (ℕ × Bool) := (fiveNoon23Wires8.map (fun q => (q.1,false))) ++ fiveNoon23Fix8

def fiveNoon23Wires9_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon23Wires9 : List (ℕ × MaskRewire 11) := fiveNoon23Wires9_0

def fiveNoon23Fix10 : List (ℕ × Bool) := (fiveNoon23Wires9.map (fun q => (q.1,false))) ++ fiveNoon23Fix9

def fiveNoon23Wires10_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon23Wires10 : List (ℕ × MaskRewire 11) := fiveNoon23Wires10_0

def fiveNoon23Fix11 : List (ℕ × Bool) := (fiveNoon23Wires10.map (fun q => (q.1,false))) ++ fiveNoon23Fix10

def fiveNoon23Wires11_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveNoon23Wires11 : List (ℕ × MaskRewire 11) := fiveNoon23Wires11_0

def fiveNoon23Fix12 : List (ℕ × Bool) := (fiveNoon23Wires11.map (fun q => (q.1,false))) ++ fiveNoon23Fix11

def fiveNoon23Wires12_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon23Wires12_1 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon23Wires12_2 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon23Wires12 : List (ℕ × MaskRewire 11) := fiveNoon23Wires12_0 ++ fiveNoon23Wires12_1 ++ fiveNoon23Wires12_2

def fiveNoon23Fix13 : List (ℕ × Bool) := (fiveNoon23Wires12.map (fun q => (q.1,false))) ++ fiveNoon23Fix12

def fiveNoon23Wires13_0 : List (ℕ × MaskRewire 11) := [
  (236, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (364, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (428, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (460, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (620, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (684, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (716, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveNoon23Wires13_1 : List (ℕ × MaskRewire 11) := [
  (812, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (844, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (908, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1132, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1196, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1228, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1324, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveNoon23Wires13_2 : List (ℕ × MaskRewire 11) := [
  (1356, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1420, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1580, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1612, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1676, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1804, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveNoon23Wires13 : List (ℕ × MaskRewire 11) := fiveNoon23Wires13_0 ++ fiveNoon23Wires13_1 ++ fiveNoon23Wires13_2

def fiveNoon23Fix14 : List (ℕ × Bool) := (fiveNoon23Wires13.map (fun q => (q.1,false))) ++ fiveNoon23Fix13

def fiveNoon23Fix15 : List (ℕ × Bool) := (236,true) :: fiveNoon23Fix13

def fiveNoon23Fix16 : List (ℕ × Bool) := (226,true) :: fiveNoon23Fix12

def fiveNoon23Fix17 : List (ℕ × Bool) := (14,true) :: fiveNoon23Fix11

def fiveNoon23Fix18 : List (ℕ × Bool) := (13,true) :: fiveNoon23Fix10

def fiveNoon23Fix19 : List (ℕ × Bool) := (11,true) :: fiveNoon23Fix9

def fiveNoon23Fix20 : List (ℕ × Bool) := (7,true) :: fiveNoon23Fix8

def fiveNoon23Fix21 : List (ℕ × Bool) := (44,true) :: fiveNoon23Fix7

def fiveNoon23Fix22 : List (ℕ × Bool) := (37,true) :: fiveNoon23Fix6

def fiveNoon23Fix23 : List (ℕ × Bool) := (35,true) :: fiveNoon23Fix5

def fiveNoon23Fix24 : List (ℕ × Bool) := (98,true) :: fiveNoon23Fix4

def fiveNoon23Fix25 : List (ℕ × Bool) := (224,true) :: fiveNoon23Fix3

def fiveNoon23Fix26 : List (ℕ × Bool) := (109,true) :: fiveNoon23Fix2

def fiveNoon23Wires26_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon23Wires26_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveNoon23Wires26 : List (ℕ × MaskRewire 11) := fiveNoon23Wires26_0 ++ fiveNoon23Wires26_1

def fiveNoon23Fix27 : List (ℕ × Bool) := (fiveNoon23Wires26.map (fun q => (q.1,false))) ++ fiveNoon23Fix26

def fiveNoon23Wires27_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveNoon23Wires27_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveNoon23Wires27 : List (ℕ × MaskRewire 11) := fiveNoon23Wires27_0 ++ fiveNoon23Wires27_1

def fiveNoon23Fix28 : List (ℕ × Bool) := (fiveNoon23Wires27.map (fun q => (q.1,false))) ++ fiveNoon23Fix27

def fiveNoon23Fix29 : List (ℕ × Bool) := (162,true) :: fiveNoon23Fix27

def fiveNoon23Fix30 : List (ℕ × Bool) := (416,true) :: fiveNoon23Fix26

def fiveNoon23Fix31 : List (ℕ × Bool) := (225,true) :: fiveNoon23Fix1

def fiveNoon23Wires31_0 : List (ℕ × MaskRewire 11) := [
  (109, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (173, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (205, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveNoon23Wires31 : List (ℕ × MaskRewire 11) := fiveNoon23Wires31_0

def fiveNoon23Fix32 : List (ℕ × Bool) := (fiveNoon23Wires31.map (fun q => (q.1,false))) ++ fiveNoon23Fix31

def fiveNoon23Wires32_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon23Wires32_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveNoon23Wires32 : List (ℕ × MaskRewire 11) := fiveNoon23Wires32_0 ++ fiveNoon23Wires32_1

def fiveNoon23Fix33 : List (ℕ × Bool) := (fiveNoon23Wires32.map (fun q => (q.1,false))) ++ fiveNoon23Fix32

def fiveNoon23Wires33_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveNoon23Wires33_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveNoon23Wires33 : List (ℕ × MaskRewire 11) := fiveNoon23Wires33_0 ++ fiveNoon23Wires33_1

def fiveNoon23Fix34 : List (ℕ × Bool) := (fiveNoon23Wires33.map (fun q => (q.1,false))) ++ fiveNoon23Fix33

def fiveNoon23Wires34_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveNoon23Wires34_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveNoon23Wires34 : List (ℕ × MaskRewire 11) := fiveNoon23Wires34_0 ++ fiveNoon23Wires34_1

def fiveNoon23Fix35 : List (ℕ × Bool) := (fiveNoon23Wires34.map (fun q => (q.1,false))) ++ fiveNoon23Fix34

def fiveNoon23Fix36 : List (ℕ × Bool) := (800,true) :: fiveNoon23Fix34

def fiveNoon23Fix37 : List (ℕ × Bool) := (352,true) :: fiveNoon23Fix33

def fiveNoon23Fix38 : List (ℕ × Bool) := (290,true) :: fiveNoon23Fix32

def fiveNoon23Fix39 : List (ℕ × Bool) := (109,true) :: fiveNoon23Fix31

def fiveNoon23Fix40 : List (ℕ × Bool) := (97,true) :: fiveNoon23Fix0

end UnionClosedBoundary.FiniteMask
