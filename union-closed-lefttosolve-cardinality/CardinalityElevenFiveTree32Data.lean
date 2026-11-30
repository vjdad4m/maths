import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,3), (2,0)]

def fiveTree32Slots : ℕ := 32316514879175786352523496892932805130819629389122835092656776488075521626471961273647722328183148499164024822496651008014730882207117577713278912001723609452022099361277299724083476040066652628808036104147513412690121975978755810885269606882714606062324870680561769175295350214771083621811744358457926543591228317311008342377211630999133459667756252786553745149381804073668363589015297790847087078476099602821022053069907463080683202126029856325582814881964527447912176598795346000401431503959662015897437431308529392437996505591943903764907836592737781925829828588211288497806958409108499211373824380504896294092929
theorem fiveTree32Slots_ok : binaryLPSlots 11 fiveTree32Shape fiveTree32Slots := by decide +kernel

def fiveTree32Fix0 : List (ℕ × Bool) := []

def fiveTree32Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires0_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires0 : List (ℕ × MaskRewire 11) := fiveTree32Wires0_0 ++ fiveTree32Wires0_1

def fiveTree32Fix1 : List (ℕ × Bool) := (fiveTree32Wires0.map (fun q => (q.1,false))) ++ fiveTree32Fix0

def fiveTree32Wires1_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree32Wires1_1 : List (ℕ × MaskRewire 11) := [
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree32Wires1 : List (ℕ × MaskRewire 11) := fiveTree32Wires1_0 ++ fiveTree32Wires1_1

def fiveTree32Fix2 : List (ℕ × Bool) := (fiveTree32Wires1.map (fun q => (q.1,false))) ++ fiveTree32Fix1

def fiveTree32Wires2_0 : List (ℕ × MaskRewire 11) := [
  (81, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (146, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (148, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (273, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires2_1 : List (ℕ × MaskRewire 11) := [
  (274, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (276, [1, 2, 0, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires2 : List (ℕ × MaskRewire 11) := fiveTree32Wires2_0 ++ fiveTree32Wires2_1

def fiveTree32Fix3 : List (ℕ × Bool) := (fiveTree32Wires2.map (fun q => (q.1,false))) ++ fiveTree32Fix2

def fiveTree32Wires3_0 : List (ℕ × MaskRewire 11) := [
  (19, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (22, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree32Wires3 : List (ℕ × MaskRewire 11) := fiveTree32Wires3_0

def fiveTree32Fix4 : List (ℕ × Bool) := (fiveTree32Wires3.map (fun q => (q.1,false))) ++ fiveTree32Fix3

def fiveTree32Wires4_0 : List (ℕ × MaskRewire 11) := [
  (25, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (28, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree32Wires4 : List (ℕ × MaskRewire 11) := fiveTree32Wires4_0

def fiveTree32Fix5 : List (ℕ × Bool) := (fiveTree32Wires4.map (fun q => (q.1,false))) ++ fiveTree32Fix4

def fiveTree32Wires5_0 : List (ℕ × MaskRewire 11) := [
  (88, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (152, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (280, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires5 : List (ℕ × MaskRewire 11) := fiveTree32Wires5_0

def fiveTree32Fix6 : List (ℕ × Bool) := (fiveTree32Wires5.map (fun q => (q.1,false))) ++ fiveTree32Fix5

def fiveTree32Wires6_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree32Wires6 : List (ℕ × MaskRewire 11) := fiveTree32Wires6_0

def fiveTree32Fix7 : List (ℕ × Bool) := (fiveTree32Wires6.map (fun q => (q.1,false))) ++ fiveTree32Fix6

def fiveTree32Wires7_0 : List (ℕ × MaskRewire 11) := [
  (208, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (336, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (400, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def fiveTree32Wires7 : List (ℕ × MaskRewire 11) := fiveTree32Wires7_0

def fiveTree32Fix8 : List (ℕ × Bool) := (fiveTree32Wires7.map (fun q => (q.1,false))) ++ fiveTree32Fix7

def fiveTree32Wires8_0 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1664, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1792, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def fiveTree32Wires8 : List (ℕ × MaskRewire 11) := fiveTree32Wires8_0

def fiveTree32Fix9 : List (ℕ × Bool) := (fiveTree32Wires8.map (fun q => (q.1,false))) ++ fiveTree32Fix8

def fiveTree32Fix10 : List (ℕ × Bool) := (1600,true) :: fiveTree32Fix8

def fiveTree32Fix11 : List (ℕ × Bool) := (208,true) :: fiveTree32Fix7

def fiveTree32Fix12 : List (ℕ × Bool) := (1537,true) :: fiveTree32Fix6

def fiveTree32Fix13 : List (ℕ × Bool) := (88,true) :: fiveTree32Fix5

def fiveTree32Fix14 : List (ℕ × Bool) := (25,true) :: fiveTree32Fix4

def fiveTree32Fix15 : List (ℕ × Bool) := (19,true) :: fiveTree32Fix3

def fiveTree32Fix16 : List (ℕ × Bool) := (81,true) :: fiveTree32Fix2

def fiveTree32Fix17 : List (ℕ × Bool) := (193,true) :: fiveTree32Fix1

def fiveTree32Fix18 : List (ℕ × Bool) := (67,true) :: fiveTree32Fix0

end UnionClosedBoundary.FiniteMask
