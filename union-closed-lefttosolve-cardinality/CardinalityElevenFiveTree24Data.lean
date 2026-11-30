import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,4), (2,0)]

def fiveTree24Slots : ℕ := 32317006063786732787483167986165934247577885408528293491530658567638424255796342084401531908897513879427073494012100492497730345170643150946426592377426176828387928021837828872688700272723547525435528280236421804493324854498368123923449392045680008897223295515605873186404095541991796041987716228892311005809126585699279231272139406918839845506247519153544447589893988404146886758187238723040044825826865524416499341264238677309139334642321327549936865945973031282859769679257395966653886655108543190145874178296868080075992942078965696551751775418520847437953756642893639939850675606360677204536993339652395050788993
theorem fiveTree24Slots_ok : binaryLPSlots 11 fiveTree24Shape fiveTree24Slots := by decide +kernel

def fiveTree24Fix0 : List (ℕ × Bool) := []

def fiveTree24Wires0_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree24Wires0_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 6, 7, 5, 8, 9, 10])]

def fiveTree24Wires0_2 : List (ℕ × MaskRewire 11) := [
  (134, [2, 0, 1, 3, 4, 6, 7, 5, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 6, 7, 5, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 6, 7, 5, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10]),
  (261, [0, 2, 1, 3, 4, 6, 7, 8, 5, 9, 10]),
  (262, [2, 0, 1, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveTree24Wires0_3 : List (ℕ × MaskRewire 11) := [
  (265, [0, 2, 3, 1, 4, 6, 7, 8, 5, 9, 10]),
  (266, [2, 0, 3, 1, 4, 6, 7, 8, 5, 9, 10]),
  (268, [2, 3, 0, 1, 4, 6, 7, 8, 5, 9, 10])]

def fiveTree24Wires0 : List (ℕ × MaskRewire 11) := fiveTree24Wires0_0 ++ fiveTree24Wires0_1 ++ fiveTree24Wires0_2 ++ fiveTree24Wires0_3

def fiveTree24Fix1 : List (ℕ × Bool) := (fiveTree24Wires0.map (fun q => (q.1,false))) ++ fiveTree24Fix0

def fiveTree24Wires1_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree24Wires1_1 : List (ℕ × MaskRewire 11) := [
  (168, [1, 2, 3, 0, 4, 5, 7, 6, 8, 9, 10]),
  (193, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 7, 5, 6, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 7, 5, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires1_2 : List (ℕ × MaskRewire 11) := [
  (292, [1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10]),
  (296, [1, 2, 3, 0, 4, 5, 7, 8, 6, 9, 10]),
  (321, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (322, [1, 0, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (324, [1, 2, 0, 3, 4, 7, 5, 8, 6, 9, 10]),
  (328, [1, 2, 3, 0, 4, 7, 5, 8, 6, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires1_3 : List (ℕ × MaskRewire 11) := [
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (388, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (392, [1, 2, 3, 0, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires1 : List (ℕ × MaskRewire 11) := fiveTree24Wires1_0 ++ fiveTree24Wires1_1 ++ fiveTree24Wires1_2 ++ fiveTree24Wires1_3

def fiveTree24Fix2 : List (ℕ × Bool) := (fiveTree24Wires1.map (fun q => (q.1,false))) ++ fiveTree24Fix1

def fiveTree24Wires2_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree24Wires2 : List (ℕ × MaskRewire 11) := fiveTree24Wires2_0

def fiveTree24Fix3 : List (ℕ × Bool) := (fiveTree24Wires2.map (fun q => (q.1,false))) ++ fiveTree24Fix2

def fiveTree24Wires3_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree24Wires3 : List (ℕ × MaskRewire 11) := fiveTree24Wires3_0

def fiveTree24Fix4 : List (ℕ × Bool) := (fiveTree24Wires3.map (fun q => (q.1,false))) ++ fiveTree24Fix3

def fiveTree24Wires4_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveTree24Wires4 : List (ℕ × MaskRewire 11) := fiveTree24Wires4_0

def fiveTree24Fix5 : List (ℕ × Bool) := (fiveTree24Wires4.map (fun q => (q.1,false))) ++ fiveTree24Fix4

def fiveTree24Wires5_0 : List (ℕ × MaskRewire 11) := [
  (1568, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1664, [0, 1, 2, 3, 4, 6, 7, 5, 8, 9, 10]),
  (1792, [0, 1, 2, 3, 4, 6, 7, 8, 5, 9, 10])]

def fiveTree24Wires5 : List (ℕ × MaskRewire 11) := fiveTree24Wires5_0

def fiveTree24Fix6 : List (ℕ × Bool) := (fiveTree24Wires5.map (fun q => (q.1,false))) ++ fiveTree24Fix5

def fiveTree24Wires6_0 : List (ℕ × MaskRewire 11) := [
  (99, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (101, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (102, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (105, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (106, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (108, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (163, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree24Wires6_1 : List (ℕ × MaskRewire 11) := [
  (165, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (166, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (169, [0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10]),
  (170, [2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]),
  (172, [2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]),
  (195, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (197, [0, 2, 1, 3, 4, 7, 5, 6, 8, 9, 10])]

def fiveTree24Wires6_2 : List (ℕ × MaskRewire 11) := [
  (198, [2, 0, 1, 3, 4, 7, 5, 6, 8, 9, 10]),
  (201, [0, 2, 3, 1, 4, 7, 5, 6, 8, 9, 10]),
  (202, [2, 0, 3, 1, 4, 7, 5, 6, 8, 9, 10]),
  (204, [2, 3, 0, 1, 4, 7, 5, 6, 8, 9, 10]),
  (291, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (293, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (294, [2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires6_3 : List (ℕ × MaskRewire 11) := [
  (297, [0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 10]),
  (298, [2, 0, 3, 1, 4, 5, 7, 8, 6, 9, 10]),
  (300, [2, 3, 0, 1, 4, 5, 7, 8, 6, 9, 10]),
  (323, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (325, [0, 2, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (326, [2, 0, 1, 3, 4, 7, 5, 8, 6, 9, 10]),
  (329, [0, 2, 3, 1, 4, 7, 5, 8, 6, 9, 10])]

def fiveTree24Wires6_4 : List (ℕ × MaskRewire 11) := [
  (330, [2, 0, 3, 1, 4, 7, 5, 8, 6, 9, 10]),
  (332, [2, 3, 0, 1, 4, 7, 5, 8, 6, 9, 10]),
  (387, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (389, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (390, [2, 0, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (393, [0, 2, 3, 1, 4, 7, 8, 5, 6, 9, 10]),
  (394, [2, 0, 3, 1, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires6_5 : List (ℕ × MaskRewire 11) := [
  (396, [2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires6 : List (ℕ × MaskRewire 11) := fiveTree24Wires6_0 ++ fiveTree24Wires6_1 ++ fiveTree24Wires6_2 ++ fiveTree24Wires6_3 ++ fiveTree24Wires6_4 ++ fiveTree24Wires6_5

def fiveTree24Fix7 : List (ℕ × Bool) := (fiveTree24Wires6.map (fun q => (q.1,false))) ++ fiveTree24Fix6

def fiveTree24Wires7_0 : List (ℕ × MaskRewire 11) := [
  (103, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (107, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (109, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (110, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (167, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (171, [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10]),
  (173, [0, 3, 1, 2, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree24Wires7_1 : List (ℕ × MaskRewire 11) := [
  (174, [3, 0, 1, 2, 4, 5, 7, 6, 8, 9, 10]),
  (199, [0, 1, 2, 3, 4, 7, 5, 6, 8, 9, 10]),
  (203, [0, 1, 3, 2, 4, 7, 5, 6, 8, 9, 10]),
  (205, [0, 3, 1, 2, 4, 7, 5, 6, 8, 9, 10]),
  (206, [3, 0, 1, 2, 4, 7, 5, 6, 8, 9, 10]),
  (295, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (299, [0, 1, 3, 2, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires7_2 : List (ℕ × MaskRewire 11) := [
  (301, [0, 3, 1, 2, 4, 5, 7, 8, 6, 9, 10]),
  (302, [3, 0, 1, 2, 4, 5, 7, 8, 6, 9, 10]),
  (327, [0, 1, 2, 3, 4, 7, 5, 8, 6, 9, 10]),
  (331, [0, 1, 3, 2, 4, 7, 5, 8, 6, 9, 10]),
  (333, [0, 3, 1, 2, 4, 7, 5, 8, 6, 9, 10]),
  (334, [3, 0, 1, 2, 4, 7, 5, 8, 6, 9, 10]),
  (391, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires7_3 : List (ℕ × MaskRewire 11) := [
  (395, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10]),
  (397, [0, 3, 1, 2, 4, 7, 8, 5, 6, 9, 10]),
  (398, [3, 0, 1, 2, 4, 7, 8, 5, 6, 9, 10])]

def fiveTree24Wires7 : List (ℕ × MaskRewire 11) := fiveTree24Wires7_0 ++ fiveTree24Wires7_1 ++ fiveTree24Wires7_2 ++ fiveTree24Wires7_3

def fiveTree24Fix8 : List (ℕ × Bool) := (fiveTree24Wires7.map (fun q => (q.1,false))) ++ fiveTree24Fix7

def fiveTree24Wires8_0 : List (ℕ × MaskRewire 11) := [
  (227, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (229, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (230, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (233, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (234, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (236, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (355, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def fiveTree24Wires8_1 : List (ℕ × MaskRewire 11) := [
  (357, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (358, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (361, [0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (362, [2, 0, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (364, [2, 3, 0, 1, 4, 5, 6, 8, 7, 9, 10]),
  (419, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (421, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree24Wires8_2 : List (ℕ × MaskRewire 11) := [
  (422, [2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (425, [0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]),
  (426, [2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]),
  (428, [2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]),
  (451, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10]),
  (453, [0, 2, 1, 3, 4, 8, 5, 6, 7, 9, 10]),
  (454, [2, 0, 1, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveTree24Wires8_3 : List (ℕ × MaskRewire 11) := [
  (457, [0, 2, 3, 1, 4, 8, 5, 6, 7, 9, 10]),
  (458, [2, 0, 3, 1, 4, 8, 5, 6, 7, 9, 10]),
  (460, [2, 3, 0, 1, 4, 8, 5, 6, 7, 9, 10])]

def fiveTree24Wires8 : List (ℕ × MaskRewire 11) := fiveTree24Wires8_0 ++ fiveTree24Wires8_1 ++ fiveTree24Wires8_2 ++ fiveTree24Wires8_3

def fiveTree24Fix9 : List (ℕ × Bool) := (fiveTree24Wires8.map (fun q => (q.1,false))) ++ fiveTree24Fix8

def fiveTree24Fix10 : List (ℕ × Bool) := (227,true) :: fiveTree24Fix8

def fiveTree24Fix11 : List (ℕ × Bool) := (103,true) :: fiveTree24Fix7

def fiveTree24Fix12 : List (ℕ × Bool) := (99,true) :: fiveTree24Fix6

def fiveTree24Fix13 : List (ℕ × Bool) := (1568,true) :: fiveTree24Fix5

def fiveTree24Fix14 : List (ℕ × Bool) := (224,true) :: fiveTree24Fix4

def fiveTree24Fix15 : List (ℕ × Bool) := (1537,true) :: fiveTree24Fix3

def fiveTree24Fix16 : List (ℕ × Bool) := (7,true) :: fiveTree24Fix2

def fiveTree24Wires16_0 : List (ℕ × MaskRewire 11) := [
  (224, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (352, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (416, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (448, [0, 1, 2, 3, 4, 8, 5, 6, 7, 9, 10])]

def fiveTree24Wires16 : List (ℕ × MaskRewire 11) := fiveTree24Wires16_0

def fiveTree24Fix17 : List (ℕ × Bool) := (fiveTree24Wires16.map (fun q => (q.1,false))) ++ fiveTree24Fix16

def fiveTree24Fix18 : List (ℕ × Bool) := (224,true) :: fiveTree24Fix16

def fiveTree24Fix19 : List (ℕ × Bool) := (97,true) :: fiveTree24Fix1

def fiveTree24Wires19_0 : List (ℕ × MaskRewire 11) := [
  (162, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (168, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (194, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (200, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (290, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def fiveTree24Wires19_1 : List (ℕ × MaskRewire 11) := [
  (292, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (296, [0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (322, [0, 1, 2, 3, 4, 6, 5, 8, 7, 9, 10]),
  (324, [0, 2, 1, 3, 4, 6, 5, 8, 7, 9, 10]),
  (328, [0, 2, 3, 1, 4, 6, 5, 8, 7, 9, 10])]

def fiveTree24Wires19 : List (ℕ × MaskRewire 11) := fiveTree24Wires19_0 ++ fiveTree24Wires19_1

def fiveTree24Fix20 : List (ℕ × Bool) := (fiveTree24Wires19.map (fun q => (q.1,false))) ++ fiveTree24Fix19

def fiveTree24Fix21 : List (ℕ × Bool) := (162,true) :: fiveTree24Fix19

def fiveTree24Fix22 : List (ℕ × Bool) := (35,true) :: fiveTree24Fix0

def fiveTree24Wires22_0 : List (ℕ × MaskRewire 11) := [
  (69, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (74, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (137, [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10])]

def fiveTree24Wires22_1 : List (ℕ × MaskRewire 11) := [
  (138, [1, 0, 3, 2, 4, 5, 7, 6, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (262, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (265, [0, 1, 3, 2, 4, 5, 7, 8, 6, 9, 10]),
  (266, [1, 0, 3, 2, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires22 : List (ℕ × MaskRewire 11) := fiveTree24Wires22_0 ++ fiveTree24Wires22_1

def fiveTree24Fix23 : List (ℕ × Bool) := (fiveTree24Wires22.map (fun q => (q.1,false))) ++ fiveTree24Fix22

def fiveTree24Wires23_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (161, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires23 : List (ℕ × MaskRewire 11) := fiveTree24Wires23_0

def fiveTree24Fix24 : List (ℕ × Bool) := (fiveTree24Wires23.map (fun q => (q.1,false))) ++ fiveTree24Fix23

def fiveTree24Wires24_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree24Wires24 : List (ℕ × MaskRewire 11) := fiveTree24Wires24_0

def fiveTree24Fix25 : List (ℕ × Bool) := (fiveTree24Wires24.map (fun q => (q.1,false))) ++ fiveTree24Fix24

def fiveTree24Wires25_0 : List (ℕ × MaskRewire 11) := [
  (196, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (324, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (328, [0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (388, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (392, [0, 1, 3, 2, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree24Wires25 : List (ℕ × MaskRewire 11) := fiveTree24Wires25_0

def fiveTree24Fix26 : List (ℕ × Bool) := (fiveTree24Wires25.map (fun q => (q.1,false))) ++ fiveTree24Fix25

def fiveTree24Wires26_0 : List (ℕ × MaskRewire 11) := [
  (37, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (42, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree24Wires26 : List (ℕ × MaskRewire 11) := fiveTree24Wires26_0

def fiveTree24Fix27 : List (ℕ × Bool) := (fiveTree24Wires26.map (fun q => (q.1,false))) ++ fiveTree24Fix26

def fiveTree24Wires27_0 : List (ℕ × MaskRewire 11) := [
  (76, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (140, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree24Wires27 : List (ℕ × MaskRewire 11) := fiveTree24Wires27_0

def fiveTree24Fix28 : List (ℕ × Bool) := (fiveTree24Wires27.map (fun q => (q.1,false))) ++ fiveTree24Fix27

def fiveTree24Fix29 : List (ℕ × Bool) := (76,true) :: fiveTree24Fix27

def fiveTree24Fix30 : List (ℕ × Bool) := (37,true) :: fiveTree24Fix26

def fiveTree24Fix31 : List (ℕ × Bool) := (196,true) :: fiveTree24Fix25

def fiveTree24Fix32 : List (ℕ × Bool) := (193,true) :: fiveTree24Fix24

def fiveTree24Fix33 : List (ℕ × Bool) := (97,true) :: fiveTree24Fix23

def fiveTree24Fix34 : List (ℕ × Bool) := (69,true) :: fiveTree24Fix22

end UnionClosedBoundary.FiniteMask
