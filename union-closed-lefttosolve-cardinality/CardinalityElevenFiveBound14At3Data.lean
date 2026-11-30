import CardinalityElevenFiveCubePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveBoundAt3_14Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828424705909548908607625913093054479885978612236596122263033686406584445567050653778822396117032216918949613054143549251258041167129071221852282678022834557499967890972980265396071169182640866651614052932318189443928195561314973290493116174768491289774318048191179123225591430207295608212074924020620727415964307081027218992334289092157063454245546764713954920599228854837758962113026192175930604682656533596246344561528485020612430569662362665993683014606973057
theorem fiveBoundAt3_14Slots_ok : binaryLPSlots 11 fiveCubeShape fiveBoundAt3_14Slots := by decide +kernel

def fiveBoundAt3_14Fix0 : List (ℕ × Bool) := [(2032,false), (2033,true), (2034,true), (2035,true), (2036,false), (2037,true), (2038,true), (2040,false), (2041,true), (2042,false), (2044,false)]

def fiveBoundAt3_14Wires0_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (545, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires0_1 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (641, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (769, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1089, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1153, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1281, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires0 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires0_0 ++ fiveBoundAt3_14Wires0_1 ++ fiveBoundAt3_14Wires0_2

def fiveBoundAt3_14Fix1 : List (ℕ × Bool) := (fiveBoundAt3_14Wires0.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix0

def fiveBoundAt3_14Wires1_0 : List (ℕ × MaskRewire 11) := [
  (225, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (353, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (417, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (449, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (609, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (673, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (705, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_14Wires1_1 : List (ℕ × MaskRewire 11) := [
  (801, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (833, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (897, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1121, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1185, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1217, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1313, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_14Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1345, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1409, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1569, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1601, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1665, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1793, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_14Wires1 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires1_0 ++ fiveBoundAt3_14Wires1_1 ++ fiveBoundAt3_14Wires1_2

def fiveBoundAt3_14Fix2 : List (ℕ × Bool) := (fiveBoundAt3_14Wires1.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix1

def fiveBoundAt3_14Wires2_0 : List (ℕ × MaskRewire 11) := [
  (98, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (322, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (386, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires2_1 : List (ℕ × MaskRewire 11) := [
  (578, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (642, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (770, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1090, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1154, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1282, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1538, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires2 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires2_0 ++ fiveBoundAt3_14Wires2_1 ++ fiveBoundAt3_14Wires2_2

def fiveBoundAt3_14Fix3 : List (ℕ × Bool) := (fiveBoundAt3_14Wires2.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix2

def fiveBoundAt3_14Wires3_0 : List (ℕ × MaskRewire 11) := [
  (100, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (324, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (388, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires3_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (644, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (772, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1092, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1156, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1284, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires3_2 : List (ℕ × MaskRewire 11) := [
  (1540, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires3 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires3_0 ++ fiveBoundAt3_14Wires3_1 ++ fiveBoundAt3_14Wires3_2

def fiveBoundAt3_14Fix4 : List (ℕ × Bool) := (fiveBoundAt3_14Wires3.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix3

def fiveBoundAt3_14Wires4_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (672, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (704, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_14Wires4_1 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (832, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (896, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1184, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1216, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1312, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_14Wires4_2 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1408, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1568, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1600, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1664, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1792, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_14Wires4 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires4_0 ++ fiveBoundAt3_14Wires4_1 ++ fiveBoundAt3_14Wires4_2

def fiveBoundAt3_14Fix5 : List (ℕ × Bool) := (fiveBoundAt3_14Wires4.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix4

def fiveBoundAt3_14Wires5_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (515, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1027, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_14Wires5 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires5_0

def fiveBoundAt3_14Fix6 : List (ℕ × Bool) := (fiveBoundAt3_14Wires5.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix5

def fiveBoundAt3_14Wires6_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (262, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (518, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1030, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_14Wires6 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires6_0

def fiveBoundAt3_14Fix7 : List (ℕ × Bool) := (fiveBoundAt3_14Wires6.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix6

def fiveBoundAt3_14Wires7_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (517, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1029, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_14Wires7 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires7_0

def fiveBoundAt3_14Fix8 : List (ℕ × Bool) := (fiveBoundAt3_14Wires7.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix7

def fiveBoundAt3_14Wires8_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (521, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1033, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_14Wires8 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires8_0

def fiveBoundAt3_14Fix9 : List (ℕ × Bool) := (fiveBoundAt3_14Wires8.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix8

def fiveBoundAt3_14Wires9_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (524, [0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10]),
  (1036, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 5])]

def fiveBoundAt3_14Wires9 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires9_0

def fiveBoundAt3_14Fix10 : List (ℕ × Bool) := (fiveBoundAt3_14Wires9.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix9

def fiveBoundAt3_14Wires10_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_14Wires10 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires10_0

def fiveBoundAt3_14Fix11 : List (ℕ × Bool) := (fiveBoundAt3_14Wires10.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix10

def fiveBoundAt3_14Wires11_0 : List (ℕ × MaskRewire 11) := [
  (11, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_14Wires11 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires11_0

def fiveBoundAt3_14Fix12 : List (ℕ × Bool) := (fiveBoundAt3_14Wires11.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix11

def fiveBoundAt3_14Wires12_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_14Wires12 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires12_0

def fiveBoundAt3_14Fix13 : List (ℕ × Bool) := (fiveBoundAt3_14Wires12.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix12

def fiveBoundAt3_14Wires13_0 : List (ℕ × MaskRewire 11) := [
  (14, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveBoundAt3_14Wires13 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires13_0

def fiveBoundAt3_14Fix14 : List (ℕ × Bool) := (fiveBoundAt3_14Wires13.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix13

def fiveBoundAt3_14Wires14_0 : List (ℕ × MaskRewire 11) := [
  (226, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (354, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (418, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (450, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (610, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (674, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (706, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_14Wires14_1 : List (ℕ × MaskRewire 11) := [
  (802, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (834, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (898, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1122, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1186, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1218, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1314, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_14Wires14_2 : List (ℕ × MaskRewire 11) := [
  (1346, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1410, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1570, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1602, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1666, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1794, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_14Wires14 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires14_0 ++ fiveBoundAt3_14Wires14_1 ++ fiveBoundAt3_14Wires14_2

def fiveBoundAt3_14Fix15 : List (ℕ × Bool) := (fiveBoundAt3_14Wires14.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix14

def fiveBoundAt3_14Wires15_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (547, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires15_1 : List (ℕ × MaskRewire 11) := [
  (579, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (643, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (771, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1059, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1091, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1155, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1283, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires15_2 : List (ℕ × MaskRewire 11) := [
  (1539, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires15 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires15_0 ++ fiveBoundAt3_14Wires15_1 ++ fiveBoundAt3_14Wires15_2

def fiveBoundAt3_14Fix16 : List (ℕ × Bool) := (fiveBoundAt3_14Wires15.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix15

def fiveBoundAt3_14Wires16_0 : List (ℕ × MaskRewire 11) := [
  (102, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (166, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (198, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (294, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (326, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (390, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (550, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires16_1 : List (ℕ × MaskRewire 11) := [
  (582, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (646, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (774, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1062, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1094, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1158, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1286, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires16_2 : List (ℕ × MaskRewire 11) := [
  (1542, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires16 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires16_0 ++ fiveBoundAt3_14Wires16_1 ++ fiveBoundAt3_14Wires16_2

def fiveBoundAt3_14Fix17 : List (ℕ × Bool) := (fiveBoundAt3_14Wires16.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix16

def fiveBoundAt3_14Wires17_0 : List (ℕ × MaskRewire 11) := [
  (228, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (356, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (420, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (452, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (612, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (676, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (708, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10])]

def fiveBoundAt3_14Wires17_1 : List (ℕ × MaskRewire 11) := [
  (804, [0, 1, 2, 3, 4, 5, 7, 9, 6, 8, 10]),
  (836, [0, 1, 2, 3, 4, 7, 5, 9, 6, 8, 10]),
  (900, [0, 1, 2, 3, 4, 7, 9, 5, 6, 8, 10]),
  (1124, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1188, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1220, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8]),
  (1316, [0, 1, 2, 3, 4, 5, 7, 9, 6, 10, 8])]

def fiveBoundAt3_14Wires17_2 : List (ℕ × MaskRewire 11) := [
  (1348, [0, 1, 2, 3, 4, 7, 5, 9, 6, 10, 8]),
  (1412, [0, 1, 2, 3, 4, 7, 9, 5, 6, 10, 8]),
  (1572, [0, 1, 2, 3, 4, 5, 7, 9, 10, 6, 8]),
  (1604, [0, 1, 2, 3, 4, 7, 5, 9, 10, 6, 8]),
  (1668, [0, 1, 2, 3, 4, 7, 9, 5, 10, 6, 8]),
  (1796, [0, 1, 2, 3, 4, 7, 9, 10, 5, 6, 8])]

def fiveBoundAt3_14Wires17 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires17_0 ++ fiveBoundAt3_14Wires17_1 ++ fiveBoundAt3_14Wires17_2

def fiveBoundAt3_14Fix18 : List (ℕ × Bool) := (fiveBoundAt3_14Wires17.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix17

def fiveBoundAt3_14Wires18_0 : List (ℕ × MaskRewire 11) := [
  (101, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (165, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (197, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (293, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (325, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (389, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (549, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires18_1 : List (ℕ × MaskRewire 11) := [
  (581, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (645, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (773, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1061, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1093, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1157, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1285, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires18_2 : List (ℕ × MaskRewire 11) := [
  (1541, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires18 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires18_0 ++ fiveBoundAt3_14Wires18_1 ++ fiveBoundAt3_14Wires18_2

def fiveBoundAt3_14Fix19 : List (ℕ × Bool) := (fiveBoundAt3_14Wires18.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix18

def fiveBoundAt3_14Wires19_0 : List (ℕ × MaskRewire 11) := [
  (105, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (169, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (201, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (297, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (329, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (393, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (553, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def fiveBoundAt3_14Wires19_1 : List (ℕ × MaskRewire 11) := [
  (585, [0, 1, 2, 3, 4, 7, 5, 8, 9, 6, 10]),
  (649, [0, 1, 2, 3, 4, 7, 8, 5, 9, 6, 10]),
  (777, [0, 1, 2, 3, 4, 7, 8, 9, 5, 6, 10]),
  (1065, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1097, [0, 1, 2, 3, 4, 7, 5, 8, 9, 10, 6]),
  (1161, [0, 1, 2, 3, 4, 7, 8, 5, 9, 10, 6]),
  (1289, [0, 1, 2, 3, 4, 7, 8, 9, 5, 10, 6])]

def fiveBoundAt3_14Wires19_2 : List (ℕ × MaskRewire 11) := [
  (1545, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def fiveBoundAt3_14Wires19 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires19_0 ++ fiveBoundAt3_14Wires19_1 ++ fiveBoundAt3_14Wires19_2

def fiveBoundAt3_14Fix20 : List (ℕ × Bool) := (fiveBoundAt3_14Wires19.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix19

def fiveBoundAt3_14Wires20_0 : List (ℕ × MaskRewire 11) := [
  (227, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (355, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (419, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (451, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (611, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (675, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (707, [0, 1, 2, 3, 4, 8, 5, 6, 9, 7, 10])]

def fiveBoundAt3_14Wires20_1 : List (ℕ × MaskRewire 11) := [
  (803, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (835, [0, 1, 2, 3, 4, 8, 5, 9, 6, 7, 10]),
  (899, [0, 1, 2, 3, 4, 8, 9, 5, 6, 7, 10]),
  (1123, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1187, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1219, [0, 1, 2, 3, 4, 8, 5, 6, 9, 10, 7]),
  (1315, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7])]

def fiveBoundAt3_14Wires20_2 : List (ℕ × MaskRewire 11) := [
  (1347, [0, 1, 2, 3, 4, 8, 5, 9, 6, 10, 7]),
  (1411, [0, 1, 2, 3, 4, 8, 9, 5, 6, 10, 7]),
  (1571, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1603, [0, 1, 2, 3, 4, 8, 5, 9, 10, 6, 7]),
  (1667, [0, 1, 2, 3, 4, 8, 9, 5, 10, 6, 7]),
  (1795, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def fiveBoundAt3_14Wires20 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires20_0 ++ fiveBoundAt3_14Wires20_1 ++ fiveBoundAt3_14Wires20_2

def fiveBoundAt3_14Fix21 : List (ℕ × Bool) := (fiveBoundAt3_14Wires20.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix20

def fiveBoundAt3_14Fix22 : List (ℕ × Bool) := (227,true) :: fiveBoundAt3_14Fix20

def fiveBoundAt3_14Fix23 : List (ℕ × Bool) := (105,true) :: fiveBoundAt3_14Fix19

def fiveBoundAt3_14Fix24 : List (ℕ × Bool) := (101,true) :: fiveBoundAt3_14Fix18

def fiveBoundAt3_14Fix25 : List (ℕ × Bool) := (356,true) :: fiveBoundAt3_14Fix17

def fiveBoundAt3_14Fix26 : List (ℕ × Bool) := (102,true) :: fiveBoundAt3_14Fix16

def fiveBoundAt3_14Fix27 : List (ℕ × Bool) := (99,true) :: fiveBoundAt3_14Fix15

def fiveBoundAt3_14Fix28 : List (ℕ × Bool) := (226,true) :: fiveBoundAt3_14Fix14

def fiveBoundAt3_14Fix29 : List (ℕ × Bool) := (14,true) :: fiveBoundAt3_14Fix13

def fiveBoundAt3_14Fix30 : List (ℕ × Bool) := (13,true) :: fiveBoundAt3_14Fix12

def fiveBoundAt3_14Fix31 : List (ℕ × Bool) := (11,true) :: fiveBoundAt3_14Fix11

def fiveBoundAt3_14Fix32 : List (ℕ × Bool) := (7,true) :: fiveBoundAt3_14Fix10

def fiveBoundAt3_14Fix33 : List (ℕ × Bool) := (44,true) :: fiveBoundAt3_14Fix9

def fiveBoundAt3_14Fix34 : List (ℕ × Bool) := (41,true) :: fiveBoundAt3_14Fix8

def fiveBoundAt3_14Fix35 : List (ℕ × Bool) := (37,true) :: fiveBoundAt3_14Fix7

def fiveBoundAt3_14Fix36 : List (ℕ × Bool) := (38,true) :: fiveBoundAt3_14Fix6

def fiveBoundAt3_14Fix37 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_14Fix5

def fiveBoundAt3_14Fix38 : List (ℕ × Bool) := (224,true) :: fiveBoundAt3_14Fix4

def fiveBoundAt3_14Wires38_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_14Wires38_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveBoundAt3_14Wires38 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires38_0 ++ fiveBoundAt3_14Wires38_1

def fiveBoundAt3_14Fix39 : List (ℕ × Bool) := (fiveBoundAt3_14Wires38.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix38

def fiveBoundAt3_14Fix40 : List (ℕ × Bool) := (800,true) :: fiveBoundAt3_14Fix38

def fiveBoundAt3_14Fix41 : List (ℕ × Bool) := (100,true) :: fiveBoundAt3_14Fix3

def fiveBoundAt3_14Fix42 : List (ℕ × Bool) := (98,true) :: fiveBoundAt3_14Fix2

def fiveBoundAt3_14Wires42_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (672, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (800, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 9, 7, 8, 10]),
  (1184, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_14Wires42_1 : List (ℕ × MaskRewire 11) := [
  (1216, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 9, 7, 10, 8]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveBoundAt3_14Wires42 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires42_0 ++ fiveBoundAt3_14Wires42_1

def fiveBoundAt3_14Fix43 : List (ℕ × Bool) := (fiveBoundAt3_14Wires42.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix42

def fiveBoundAt3_14Wires43_0 : List (ℕ × MaskRewire 11) := [
  (388, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (644, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (772, [0, 1, 2, 3, 4, 5, 6, 9, 7, 8, 10]),
  (1156, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8]),
  (1284, [0, 1, 2, 3, 4, 5, 6, 9, 7, 10, 8]),
  (1540, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveBoundAt3_14Wires43 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires43_0

def fiveBoundAt3_14Fix44 : List (ℕ × Bool) := (fiveBoundAt3_14Wires43.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix43

def fiveBoundAt3_14Wires44_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_14Wires44_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveBoundAt3_14Wires44 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires44_0 ++ fiveBoundAt3_14Wires44_1

def fiveBoundAt3_14Fix45 : List (ℕ × Bool) := (fiveBoundAt3_14Wires44.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix44

def fiveBoundAt3_14Wires45_0 : List (ℕ × MaskRewire 11) := [
  (164, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (292, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 8, 9, 7, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def fiveBoundAt3_14Wires45_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 8, 9, 10, 7])]

def fiveBoundAt3_14Wires45 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires45_0 ++ fiveBoundAt3_14Wires45_1

def fiveBoundAt3_14Fix46 : List (ℕ × Bool) := (fiveBoundAt3_14Wires45.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix45

def fiveBoundAt3_14Fix47 : List (ℕ × Bool) := (164,true) :: fiveBoundAt3_14Fix45

def fiveBoundAt3_14Fix48 : List (ℕ × Bool) := (162,true) :: fiveBoundAt3_14Fix44

def fiveBoundAt3_14Fix49 : List (ℕ × Bool) := (388,true) :: fiveBoundAt3_14Fix43

def fiveBoundAt3_14Fix50 : List (ℕ × Bool) := (416,true) :: fiveBoundAt3_14Fix42

def fiveBoundAt3_14Fix51 : List (ℕ × Bool) := (225,true) :: fiveBoundAt3_14Fix1

def fiveBoundAt3_14Wires51_0 : List (ℕ × MaskRewire 11) := [
  (290, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (386, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (546, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (578, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (642, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1058, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_14Wires51_1 : List (ℕ × MaskRewire 11) := [
  (1090, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1154, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveBoundAt3_14Wires51 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires51_0 ++ fiveBoundAt3_14Wires51_1

def fiveBoundAt3_14Fix52 : List (ℕ × Bool) := (fiveBoundAt3_14Wires51.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix51

def fiveBoundAt3_14Wires52_0 : List (ℕ × MaskRewire 11) := [
  (800, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (832, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (896, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1312, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1344, [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9]),
  (1408, [0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 10, 8, 9])]

def fiveBoundAt3_14Wires52_1 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 10, 8, 9]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 10, 8, 9])]

def fiveBoundAt3_14Wires52 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires52_0 ++ fiveBoundAt3_14Wires52_1

def fiveBoundAt3_14Fix53 : List (ℕ × Bool) := (fiveBoundAt3_14Wires52.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix52

def fiveBoundAt3_14Wires53_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (608, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (672, [0, 1, 2, 3, 4, 5, 7, 6, 9, 8, 10]),
  (704, [0, 1, 2, 3, 4, 7, 5, 6, 9, 8, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_14Wires53_1 : List (ℕ × MaskRewire 11) := [
  (1184, [0, 1, 2, 3, 4, 5, 7, 6, 9, 10, 8]),
  (1216, [0, 1, 2, 3, 4, 7, 5, 6, 9, 10, 8])]

def fiveBoundAt3_14Wires53 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires53_0 ++ fiveBoundAt3_14Wires53_1

def fiveBoundAt3_14Fix54 : List (ℕ × Bool) := (fiveBoundAt3_14Wires53.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix53

def fiveBoundAt3_14Wires54_0 : List (ℕ × MaskRewire 11) := [
  (292, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (388, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (548, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (580, [0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 10]),
  (644, [0, 1, 2, 3, 4, 6, 7, 5, 9, 8, 10]),
  (1060, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_14Wires54_1 : List (ℕ × MaskRewire 11) := [
  (1092, [0, 1, 2, 3, 4, 6, 5, 7, 9, 10, 8]),
  (1156, [0, 1, 2, 3, 4, 6, 7, 5, 9, 10, 8])]

def fiveBoundAt3_14Wires54 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires54_0 ++ fiveBoundAt3_14Wires54_1

def fiveBoundAt3_14Fix55 : List (ℕ × Bool) := (fiveBoundAt3_14Wires54.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix54

def fiveBoundAt3_14Wires55_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_14Wires55 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires55_0

def fiveBoundAt3_14Fix56 : List (ℕ × Bool) := (fiveBoundAt3_14Wires55.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix55

def fiveBoundAt3_14Wires56_0 : List (ℕ × MaskRewire 11) := [
  (38, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (134, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_14Wires56 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires56_0

def fiveBoundAt3_14Fix57 : List (ℕ × Bool) := (fiveBoundAt3_14Wires56.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix56

def fiveBoundAt3_14Wires57_0 : List (ℕ × MaskRewire 11) := [
  (259, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 8])]

def fiveBoundAt3_14Wires57 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires57_0

def fiveBoundAt3_14Fix58 : List (ℕ × Bool) := (fiveBoundAt3_14Wires57.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix57

def fiveBoundAt3_14Wires58_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_14Wires58 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires58_0

def fiveBoundAt3_14Fix59 : List (ℕ × Bool) := (fiveBoundAt3_14Wires58.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix58

def fiveBoundAt3_14Wires59_0 : List (ℕ × MaskRewire 11) := [
  (41, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_14Wires59 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires59_0

def fiveBoundAt3_14Fix60 : List (ℕ × Bool) := (fiveBoundAt3_14Wires59.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix59

def fiveBoundAt3_14Wires60_0 : List (ℕ × MaskRewire 11) := [
  (44, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (76, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveBoundAt3_14Wires60 : List (ℕ × MaskRewire 11) := fiveBoundAt3_14Wires60_0

def fiveBoundAt3_14Fix61 : List (ℕ × Bool) := (fiveBoundAt3_14Wires60.map (fun q => (q.1,false))) ++ fiveBoundAt3_14Fix60

def fiveBoundAt3_14Fix62 : List (ℕ × Bool) := (44,true) :: fiveBoundAt3_14Fix60

def fiveBoundAt3_14Fix63 : List (ℕ × Bool) := (41,true) :: fiveBoundAt3_14Fix59

def fiveBoundAt3_14Fix64 : List (ℕ × Bool) := (37,true) :: fiveBoundAt3_14Fix58

def fiveBoundAt3_14Fix65 : List (ℕ × Bool) := (259,true) :: fiveBoundAt3_14Fix57

def fiveBoundAt3_14Fix66 : List (ℕ × Bool) := (38,true) :: fiveBoundAt3_14Fix56

def fiveBoundAt3_14Fix67 : List (ℕ × Bool) := (35,true) :: fiveBoundAt3_14Fix55

def fiveBoundAt3_14Fix68 : List (ℕ × Bool) := (292,true) :: fiveBoundAt3_14Fix54

def fiveBoundAt3_14Fix69 : List (ℕ × Bool) := (352,true) :: fiveBoundAt3_14Fix53

def fiveBoundAt3_14Fix70 : List (ℕ × Bool) := (800,true) :: fiveBoundAt3_14Fix52

def fiveBoundAt3_14Fix71 : List (ℕ × Bool) := (290,true) :: fiveBoundAt3_14Fix51

def fiveBoundAt3_14Fix72 : List (ℕ × Bool) := (97,true) :: fiveBoundAt3_14Fix0

end UnionClosedBoundary.FiniteMask
