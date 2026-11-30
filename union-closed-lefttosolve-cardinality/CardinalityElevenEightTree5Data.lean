import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree5Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (1,1), (1,1)]

def eightTree5Slots : ℕ := 32317006071311007298962968279540718385838750394172208974522296556464285464425796645202053681190821834545829673272658497816269890319590951002997462606725966234927094655844251290167530325522108678680244530813608566929330604448519795168643154059337245619371992918391137564903987713331186003999329220831114052198821678334303453058888790109963258693467641044560195059456321847876538623190240165060963929950463295846858666368597641645173485990313338100099327254169781381043361187376261550829633999564476217150856368876779867585430051915131364767207960186393097503985640966633594077707760285369793021547821458945075663399041
theorem eightTree5Slots_ok : binaryLPSlots 11 eightTree5Shape eightTree5Slots := by decide +kernel

def eightTree5Fix0 : List (ℕ × Bool) := []

def eightTree5Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def eightTree5Wires0_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (261, [0, 2, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (262, [2, 0, 1, 3, 4, 7, 8, 5, 6, 9, 10]),
  (265, [0, 2, 3, 1, 4, 7, 8, 5, 6, 9, 10])]

def eightTree5Wires0_2 : List (ℕ × MaskRewire 11) := [
  (266, [2, 0, 3, 1, 4, 7, 8, 5, 6, 9, 10]),
  (268, [2, 3, 0, 1, 4, 7, 8, 5, 6, 9, 10]),
  (273, [0, 2, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (274, [2, 0, 3, 4, 1, 7, 8, 5, 6, 9, 10]),
  (276, [2, 3, 0, 4, 1, 7, 8, 5, 6, 9, 10]),
  (280, [2, 3, 4, 0, 1, 7, 8, 5, 6, 9, 10]),
  (1027, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1029, [0, 2, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1030, [2, 0, 1, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1033, [0, 2, 3, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1034, [2, 0, 3, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1036, [2, 3, 0, 1, 4, 7, 8, 9, 10, 5, 6]),
  (1041, [0, 2, 3, 4, 1, 7, 8, 9, 10, 5, 6]),
  (1042, [2, 0, 3, 4, 1, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1044, [2, 3, 0, 4, 1, 7, 8, 9, 10, 5, 6]),
  (1048, [2, 3, 4, 0, 1, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires0 : List (ℕ × MaskRewire 11) := eightTree5Wires0_0 ++ eightTree5Wires0_1 ++ eightTree5Wires0_2 ++ eightTree5Wires0_3 ++ eightTree5Wires0_4

def eightTree5Fix1 : List (ℕ × Bool) := (eightTree5Wires0.map (fun q => (q.1,false))) ++ eightTree5Fix0

def eightTree5Wires1_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (112, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (385, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (386, [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10])]

def eightTree5Wires1_1 : List (ℕ × MaskRewire 11) := [
  (388, [1, 2, 0, 3, 4, 7, 8, 5, 6, 9, 10]),
  (392, [1, 2, 3, 0, 4, 7, 8, 5, 6, 9, 10]),
  (400, [1, 2, 3, 4, 0, 7, 8, 5, 6, 9, 10]),
  (1537, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1538, [1, 0, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1540, [1, 2, 0, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1544, [1, 2, 3, 0, 4, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1552, [1, 2, 3, 4, 0, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires1 : List (ℕ × MaskRewire 11) := eightTree5Wires1_0 ++ eightTree5Wires1_1 ++ eightTree5Wires1_2

def eightTree5Fix2 : List (ℕ × Bool) := (eightTree5Wires1.map (fun q => (q.1,false))) ++ eightTree5Fix1

def eightTree5Wires2_0 : List (ℕ × MaskRewire 11) := [
  (321, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (328, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (336, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1090, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def eightTree5Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1092, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1096, [1, 2, 3, 0, 4, 5, 6, 9, 10, 7, 8]),
  (1104, [1, 2, 3, 4, 0, 5, 6, 9, 10, 7, 8]),
  (1281, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8]),
  (1282, [1, 0, 2, 3, 4, 9, 10, 5, 6, 7, 8]),
  (1284, [1, 2, 0, 3, 4, 9, 10, 5, 6, 7, 8]),
  (1288, [1, 2, 3, 0, 4, 9, 10, 5, 6, 7, 8])]

def eightTree5Wires2_2 : List (ℕ × MaskRewire 11) := [
  (1296, [1, 2, 3, 4, 0, 9, 10, 5, 6, 7, 8])]

def eightTree5Wires2 : List (ℕ × MaskRewire 11) := eightTree5Wires2_0 ++ eightTree5Wires2_1 ++ eightTree5Wires2_2

def eightTree5Fix3 : List (ℕ × Bool) := (eightTree5Wires2.map (fun q => (q.1,false))) ++ eightTree5Fix2

def eightTree5Wires3_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def eightTree5Wires3_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def eightTree5Wires3 : List (ℕ × MaskRewire 11) := eightTree5Wires3_0 ++ eightTree5Wires3_1

def eightTree5Fix4 : List (ℕ × Bool) := (eightTree5Wires3.map (fun q => (q.1,false))) ++ eightTree5Fix3

def eightTree5Wires4_0 : List (ℕ × MaskRewire 11) := [
  (352, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (1120, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1408, [0, 1, 2, 3, 4, 9, 10, 5, 6, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6]),
  (1792, [0, 1, 2, 3, 4, 9, 10, 7, 8, 5, 6])]

def eightTree5Wires4 : List (ℕ × MaskRewire 11) := eightTree5Wires4_0

def eightTree5Fix5 : List (ℕ × Bool) := (eightTree5Wires4.map (fun q => (q.1,false))) ++ eightTree5Fix4

def eightTree5Wires5_0 : List (ℕ × MaskRewire 11) := [
  (1344, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def eightTree5Wires5 : List (ℕ × MaskRewire 11) := eightTree5Wires5_0

def eightTree5Fix6 : List (ℕ × Bool) := (eightTree5Wires5.map (fun q => (q.1,false))) ++ eightTree5Fix5

def eightTree5Wires6_0 : List (ℕ × MaskRewire 11) := [
  (71, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (75, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (77, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (78, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (83, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (85, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (86, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def eightTree5Wires6_1 : List (ℕ × MaskRewire 11) := [
  (89, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (90, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (92, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (263, [0, 1, 2, 3, 4, 7, 8, 5, 6, 9, 10]),
  (267, [0, 1, 3, 2, 4, 7, 8, 5, 6, 9, 10]),
  (269, [0, 3, 1, 2, 4, 7, 8, 5, 6, 9, 10]),
  (270, [3, 0, 1, 2, 4, 7, 8, 5, 6, 9, 10])]

def eightTree5Wires6_2 : List (ℕ × MaskRewire 11) := [
  (275, [0, 1, 3, 4, 2, 7, 8, 5, 6, 9, 10]),
  (277, [0, 3, 1, 4, 2, 7, 8, 5, 6, 9, 10]),
  (278, [3, 0, 1, 4, 2, 7, 8, 5, 6, 9, 10]),
  (281, [0, 3, 4, 1, 2, 7, 8, 5, 6, 9, 10]),
  (282, [3, 0, 4, 1, 2, 7, 8, 5, 6, 9, 10]),
  (284, [3, 4, 0, 1, 2, 7, 8, 5, 6, 9, 10]),
  (1031, [0, 1, 2, 3, 4, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires6_3 : List (ℕ × MaskRewire 11) := [
  (1035, [0, 1, 3, 2, 4, 7, 8, 9, 10, 5, 6]),
  (1037, [0, 3, 1, 2, 4, 7, 8, 9, 10, 5, 6]),
  (1038, [3, 0, 1, 2, 4, 7, 8, 9, 10, 5, 6]),
  (1043, [0, 1, 3, 4, 2, 7, 8, 9, 10, 5, 6]),
  (1045, [0, 3, 1, 4, 2, 7, 8, 9, 10, 5, 6]),
  (1046, [3, 0, 1, 4, 2, 7, 8, 9, 10, 5, 6]),
  (1049, [0, 3, 4, 1, 2, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires6_4 : List (ℕ × MaskRewire 11) := [
  (1050, [3, 0, 4, 1, 2, 7, 8, 9, 10, 5, 6]),
  (1052, [3, 4, 0, 1, 2, 7, 8, 9, 10, 5, 6])]

def eightTree5Wires6 : List (ℕ × MaskRewire 11) := eightTree5Wires6_0 ++ eightTree5Wires6_1 ++ eightTree5Wires6_2 ++ eightTree5Wires6_3 ++ eightTree5Wires6_4

def eightTree5Fix7 : List (ℕ × Bool) := (eightTree5Wires6.map (fun q => (q.1,false))) ++ eightTree5Fix6

def eightTree5Fix8 : List (ℕ × Bool) := (71,true) :: eightTree5Fix6

def eightTree5Fix9 : List (ℕ × Bool) := (1344,true) :: eightTree5Fix5

def eightTree5Fix10 : List (ℕ × Bool) := (352,true) :: eightTree5Fix4

def eightTree5Fix11 : List (ℕ × Bool) := (7,true) :: eightTree5Fix3

def eightTree5Fix12 : List (ℕ × Bool) := (321,true) :: eightTree5Fix2

def eightTree5Fix13 : List (ℕ × Bool) := (97,true) :: eightTree5Fix1

def eightTree5Fix14 : List (ℕ × Bool) := (67,true) :: eightTree5Fix0

end UnionClosedBoundary.FiniteMask
