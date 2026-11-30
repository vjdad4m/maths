import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (1,1), (2,0)]

def sevenTree8Slots : ℕ := 32317006071311007298962968279540718385838750394172208974522296556464285464425796645202053681190821834545829673272658497816269890319590951002997462606725963824614667734811662840714222748615184660863456887828483307879970375890173261790493449540931839627150941255255141030271516075893391088525693910967177061481526916856971501796713895270259017114543327025639279001894091853029596342273826839410271160065901507475721058721249846512544013725092354199987829345268926016250197216637166017849888907263159276294269278845232198631969965849391618358894300847555290855219098910719970681038575233130962562815346569288325502920833
theorem sevenTree8Slots_ok : binaryLPSlots 11 sevenTree8Shape sevenTree8Slots := by decide +kernel

def sevenTree8Fix0 : List (ℕ × Bool) := []

def sevenTree8Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires0_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (261, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (262, [2, 0, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (265, [0, 2, 3, 1, 4, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires0_2 : List (ℕ × MaskRewire 11) := [
  (266, [2, 0, 3, 1, 4, 7, 8, 5, 6, 9, 10]),
  (268, [2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 10]),
  (273, [0, 2, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (274, [2, 0, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (276, [2, 3, 0, 4, 1, 7, 8, 5, 6, 9, 10]),
  (280, [2, 3, 4, 0, 1, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires0 : List (ℕ × MaskRewire 11) := sevenTree8Wires0_0 ++ sevenTree8Wires0_1 ++ sevenTree8Wires0_2

def sevenTree8Fix1 : List (ℕ × Bool) := (sevenTree8Wires0.map (fun q => (q.1,false))) ++ sevenTree8Fix0

def sevenTree8Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires1 : List (ℕ × MaskRewire 11) := sevenTree8Wires1_0 ++ sevenTree8Wires1_1

def sevenTree8Fix2 : List (ℕ × Bool) := (sevenTree8Wires1.map (fun q => (q.1,false))) ++ sevenTree8Fix1

def sevenTree8Wires2_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (112, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires2_1 : List (ℕ × MaskRewire 11) := [
  (388, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (392, [1, 2, 3, 0, 4, 7, 8, 5, 6, 9, 10]),
  (400, [1, 2, 3, 4, 0, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires2 : List (ℕ × MaskRewire 11) := sevenTree8Wires2_0 ++ sevenTree8Wires2_1

def sevenTree8Fix3 : List (ℕ × Bool) := (sevenTree8Wires2.map (fun q => (q.1,false))) ++ sevenTree8Fix2

def sevenTree8Wires3_0 : List (ℕ × MaskRewire 11) := [
  (321, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (336, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires3 : List (ℕ × MaskRewire 11) := sevenTree8Wires3_0

def sevenTree8Fix4 : List (ℕ × Bool) := (sevenTree8Wires3.map (fun q => (q.1,false))) ++ sevenTree8Fix3

def sevenTree8Wires4_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires4 : List (ℕ × MaskRewire 11) := sevenTree8Wires4_0

def sevenTree8Fix5 : List (ℕ × Bool) := (sevenTree8Wires4.map (fun q => (q.1,false))) ++ sevenTree8Fix4

def sevenTree8Wires5_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires5 : List (ℕ × MaskRewire 11) := sevenTree8Wires5_0

def sevenTree8Fix6 : List (ℕ × Bool) := (sevenTree8Wires5.map (fun q => (q.1,false))) ++ sevenTree8Fix5

def sevenTree8Wires6_0 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1792, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires6 : List (ℕ × MaskRewire 11) := sevenTree8Wires6_0

def sevenTree8Fix7 : List (ℕ × Bool) := (sevenTree8Wires6.map (fun q => (q.1,false))) ++ sevenTree8Fix6

def sevenTree8Wires7_0 : List (ℕ × MaskRewire 11) := [
  (71, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (75, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (77, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (78, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (83, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (85, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (86, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sevenTree8Wires7_1 : List (ℕ × MaskRewire 11) := [
  (89, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (90, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (92, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (263, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (267, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10]),
  (269, [0, 3, 1, 2, 4, 7, 8, 5, 6, 9, 10]),
  (270, [3, 0, 1, 2, 4, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires7_2 : List (ℕ × MaskRewire 11) := [
  (275, [0, 1, 3, 4, 2, 7, 8, 5, 6, 9, 10]),
  (277, [0, 3, 1, 4, 2, 7, 8, 5, 6, 9, 10]),
  (278, [3, 0, 1, 4, 2, 7, 8, 5, 6, 9, 10]),
  (281, [0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10]),
  (282, [3, 0, 4, 1, 2, 7, 8, 5, 6, 9, 10]),
  (284, [3, 4, 0, 1, 2, 7, 8, 5, 6, 9, 10])]

def sevenTree8Wires7 : List (ℕ × MaskRewire 11) := sevenTree8Wires7_0 ++ sevenTree8Wires7_1 ++ sevenTree8Wires7_2

def sevenTree8Fix8 : List (ℕ × Bool) := (sevenTree8Wires7.map (fun q => (q.1,false))) ++ sevenTree8Fix7

def sevenTree8Fix9 : List (ℕ × Bool) := (71,true) :: sevenTree8Fix7

def sevenTree8Fix10 : List (ℕ × Bool) := (1600,true) :: sevenTree8Fix6

def sevenTree8Fix11 : List (ℕ × Bool) := (352,true) :: sevenTree8Fix5

def sevenTree8Fix12 : List (ℕ × Bool) := (1537,true) :: sevenTree8Fix4

def sevenTree8Fix13 : List (ℕ × Bool) := (321,true) :: sevenTree8Fix3

def sevenTree8Fix14 : List (ℕ × Bool) := (97,true) :: sevenTree8Fix2

def sevenTree8Fix15 : List (ℕ × Bool) := (7,true) :: sevenTree8Fix1

def sevenTree8Fix16 : List (ℕ × Bool) := (67,true) :: sevenTree8Fix0

end UnionClosedBoundary.FiniteMask
