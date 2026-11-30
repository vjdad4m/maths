import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,3), (2,0)]

def sixTree12Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936907506877266150676912114383571334198922661037397040086529527714897548149663868817841704412020585144862059512677618115710304196024207911046270394153852946741943192102630309508451739767963232578870702882000071626282106701005503031537642355131261850972364234827795551196901128842157458821246003386620682278054322696239749486339744923471607588969530111488891350777120486209744325539342472190035045970962498651277743957147627451125256897961859419349531046242433
theorem sixTree12Slots_ok : binaryLPSlots 11 sixTree12Shape sixTree12Slots := by decide +kernel

def sixTree12Fix0 : List (ℕ × Bool) := []

def sixTree12Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires0_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 7, 6, 8, 9, 10])]

def sixTree12Wires0_2 : List (ℕ × MaskRewire 11) := [
  (138, [2, 0, 3, 1, 4, 5, 7, 6, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 7, 6, 8, 9, 10]),
  (145, [0, 2, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (146, [2, 0, 3, 4, 1, 5, 7, 6, 8, 9, 10]),
  (148, [2, 3, 0, 4, 1, 5, 7, 6, 8, 9, 10]),
  (152, [2, 3, 4, 0, 1, 5, 7, 6, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires0_3 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 7, 8, 6, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 7, 8, 6, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 7, 8, 6, 9, 10]),
  (273, [0, 2, 3, 4, 1, 5, 7, 8, 6, 9, 10]),
  (274, [2, 0, 3, 4, 1, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires0_4 : List (ℕ × MaskRewire 11) := [
  (276, [2, 3, 0, 4, 1, 5, 7, 8, 6, 9, 10]),
  (280, [2, 3, 4, 0, 1, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires0 : List (ℕ × MaskRewire 11) := sixTree12Wires0_0 ++ sixTree12Wires0_1 ++ sixTree12Wires0_2 ++ sixTree12Wires0_3 ++ sixTree12Wires0_4

def sixTree12Fix1 : List (ℕ × Bool) := (sixTree12Wires0.map (fun q => (q.1,false))) ++ sixTree12Fix0

def sixTree12Wires1_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (208, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def sixTree12Wires1_1 : List (ℕ × MaskRewire 11) := [
  (324, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (328, [1, 2, 3, 0, 4, 5, 6, 8, 7, 9, 10]),
  (336, [1, 2, 3, 4, 0, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10]),
  (392, [1, 2, 3, 0, 4, 5, 8, 6, 7, 9, 10])]

def sixTree12Wires1_2 : List (ℕ × MaskRewire 11) := [
  (400, [1, 2, 3, 4, 0, 5, 8, 6, 7, 9, 10])]

def sixTree12Wires1 : List (ℕ × MaskRewire 11) := sixTree12Wires1_0 ++ sixTree12Wires1_1 ++ sixTree12Wires1_2

def sixTree12Fix2 : List (ℕ × Bool) := (sixTree12Wires1.map (fun q => (q.1,false))) ++ sixTree12Fix1

def sixTree12Wires2_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires2_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires2 : List (ℕ × MaskRewire 11) := sixTree12Wires2_0 ++ sixTree12Wires2_1

def sixTree12Fix3 : List (ℕ × Bool) := (sixTree12Wires2.map (fun q => (q.1,false))) ++ sixTree12Fix2

def sixTree12Wires3_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1552, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires3 : List (ℕ × MaskRewire 11) := sixTree12Wires3_0

def sixTree12Fix4 : List (ℕ × Bool) := (sixTree12Wires3.map (fun q => (q.1,false))) ++ sixTree12Fix3

def sixTree12Wires4_0 : List (ℕ × MaskRewire 11) := [
  (1600, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1664, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1792, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires4 : List (ℕ × MaskRewire 11) := sixTree12Wires4_0

def sixTree12Fix5 : List (ℕ × Bool) := (sixTree12Wires4.map (fun q => (q.1,false))) ++ sixTree12Fix4

def sixTree12Wires5_0 : List (ℕ × MaskRewire 11) := [
  (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires5 : List (ℕ × MaskRewire 11) := sixTree12Wires5_0

def sixTree12Fix6 : List (ℕ × Bool) := (sixTree12Wires5.map (fun q => (q.1,false))) ++ sixTree12Fix5

def sixTree12Wires6_0 : List (ℕ × MaskRewire 11) := [
  (71, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (75, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (77, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (78, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (83, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (85, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (86, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires6_1 : List (ℕ × MaskRewire 11) := [
  (89, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (90, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (92, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (135, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (139, [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10]),
  (141, [0, 3, 1, 2, 4, 5, 7, 6, 8, 9, 10]),
  (142, [3, 0, 1, 2, 4, 5, 7, 6, 8, 9, 10])]

def sixTree12Wires6_2 : List (ℕ × MaskRewire 11) := [
  (147, [0, 1, 3, 4, 2, 5, 7, 6, 8, 9, 10]),
  (149, [0, 3, 1, 4, 2, 5, 7, 6, 8, 9, 10]),
  (150, [3, 0, 1, 4, 2, 5, 7, 6, 8, 9, 10]),
  (153, [0, 3, 4, 1, 2, 5, 7, 6, 8, 9, 10]),
  (154, [3, 0, 4, 1, 2, 5, 7, 6, 8, 9, 10]),
  (156, [3, 4, 0, 1, 2, 5, 7, 6, 8, 9, 10]),
  (263, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires6_3 : List (ℕ × MaskRewire 11) := [
  (267, [0, 1, 3, 2, 4, 5, 7, 8, 6, 9, 10]),
  (269, [0, 3, 1, 2, 4, 5, 7, 8, 6, 9, 10]),
  (270, [3, 0, 1, 2, 4, 5, 7, 8, 6, 9, 10]),
  (275, [0, 1, 3, 4, 2, 5, 7, 8, 6, 9, 10]),
  (277, [0, 3, 1, 4, 2, 5, 7, 8, 6, 9, 10]),
  (278, [3, 0, 1, 4, 2, 5, 7, 8, 6, 9, 10]),
  (281, [0, 3, 4, 1, 2, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires6_4 : List (ℕ × MaskRewire 11) := [
  (282, [3, 0, 4, 1, 2, 5, 7, 8, 6, 9, 10]),
  (284, [3, 4, 0, 1, 2, 5, 7, 8, 6, 9, 10])]

def sixTree12Wires6 : List (ℕ × MaskRewire 11) := sixTree12Wires6_0 ++ sixTree12Wires6_1 ++ sixTree12Wires6_2 ++ sixTree12Wires6_3 ++ sixTree12Wires6_4

def sixTree12Fix7 : List (ℕ × Bool) := (sixTree12Wires6.map (fun q => (q.1,false))) ++ sixTree12Fix6

def sixTree12Wires7_0 : List (ℕ × MaskRewire 11) := [
  (195, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (197, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (198, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (201, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (202, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (204, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (209, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires7_1 : List (ℕ × MaskRewire 11) := [
  (210, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (212, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (216, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (323, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (325, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (326, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (329, [0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10])]

def sixTree12Wires7_2 : List (ℕ × MaskRewire 11) := [
  (330, [2, 0, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (332, [2, 3, 0, 1, 4, 5, 6, 8, 7, 9, 10]),
  (337, [0, 2, 3, 4, 1, 5, 6, 8, 7, 9, 10]),
  (338, [2, 0, 3, 4, 1, 5, 6, 8, 7, 9, 10]),
  (340, [2, 3, 0, 4, 1, 5, 6, 8, 7, 9, 10]),
  (344, [2, 3, 4, 0, 1, 5, 6, 8, 7, 9, 10]),
  (387, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def sixTree12Wires7_3 : List (ℕ × MaskRewire 11) := [
  (389, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (390, [2, 0, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (393, [0, 2, 3, 1, 4, 5, 8, 6, 7, 9, 10]),
  (394, [2, 0, 3, 1, 4, 5, 8, 6, 7, 9, 10]),
  (396, [2, 3, 0, 1, 4, 5, 8, 6, 7, 9, 10]),
  (401, [0, 2, 3, 4, 1, 5, 8, 6, 7, 9, 10]),
  (402, [2, 0, 3, 4, 1, 5, 8, 6, 7, 9, 10])]

def sixTree12Wires7_4 : List (ℕ × MaskRewire 11) := [
  (404, [2, 3, 0, 4, 1, 5, 8, 6, 7, 9, 10]),
  (408, [2, 3, 4, 0, 1, 5, 8, 6, 7, 9, 10])]

def sixTree12Wires7 : List (ℕ × MaskRewire 11) := sixTree12Wires7_0 ++ sixTree12Wires7_1 ++ sixTree12Wires7_2 ++ sixTree12Wires7_3 ++ sixTree12Wires7_4

def sixTree12Fix8 : List (ℕ × Bool) := (sixTree12Wires7.map (fun q => (q.1,false))) ++ sixTree12Fix7

def sixTree12Fix9 : List (ℕ × Bool) := (195,true) :: sixTree12Fix7

def sixTree12Fix10 : List (ℕ × Bool) := (71,true) :: sixTree12Fix6

def sixTree12Fix11 : List (ℕ × Bool) := (448,true) :: sixTree12Fix5

def sixTree12Fix12 : List (ℕ × Bool) := (1600,true) :: sixTree12Fix4

def sixTree12Fix13 : List (ℕ × Bool) := (1537,true) :: sixTree12Fix3

def sixTree12Fix14 : List (ℕ × Bool) := (7,true) :: sixTree12Fix2

def sixTree12Fix15 : List (ℕ × Bool) := (193,true) :: sixTree12Fix1

def sixTree12Fix16 : List (ℕ × Bool) := (67,true) :: sixTree12Fix0

def sixTree12Wires16_0 : List (ℕ × MaskRewire 11) := [
  (133, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (138, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (146, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (261, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def sixTree12Wires16_1 : List (ℕ × MaskRewire 11) := [
  (262, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (265, [0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (266, [1, 0, 3, 2, 4, 5, 6, 8, 7, 9, 10]),
  (273, [0, 1, 3, 4, 2, 5, 6, 8, 7, 9, 10]),
  (274, [1, 0, 3, 4, 2, 5, 6, 8, 7, 9, 10])]

def sixTree12Wires16 : List (ℕ × MaskRewire 11) := sixTree12Wires16_0 ++ sixTree12Wires16_1

def sixTree12Fix17 : List (ℕ × Bool) := (sixTree12Wires16.map (fun q => (q.1,false))) ++ sixTree12Fix16

def sixTree12Wires17_0 : List (ℕ × MaskRewire 11) := [
  (13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (14, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (21, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (22, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (25, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (26, [1, 0, 4, 2, 3, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires17 : List (ℕ × MaskRewire 11) := sixTree12Wires17_0

def sixTree12Fix18 : List (ℕ × Bool) := (sixTree12Wires17.map (fun q => (q.1,false))) ++ sixTree12Fix17

def sixTree12Wires18_0 : List (ℕ × MaskRewire 11) := [
  (69, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (74, [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 3, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree12Wires18 : List (ℕ × MaskRewire 11) := sixTree12Wires18_0

def sixTree12Fix19 : List (ℕ × Bool) := (sixTree12Wires18.map (fun q => (q.1,false))) ++ sixTree12Fix18

def sixTree12Wires19_0 : List (ℕ × MaskRewire 11) := [
  (140, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (148, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (152, [0, 1, 4, 2, 3, 5, 6, 7, 8, 9, 10]),
  (268, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (276, [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10]),
  (280, [0, 1, 4, 2, 3, 5, 6, 8, 7, 9, 10])]

def sixTree12Wires19 : List (ℕ × MaskRewire 11) := sixTree12Wires19_0

def sixTree12Fix20 : List (ℕ × Bool) := (sixTree12Wires19.map (fun q => (q.1,false))) ++ sixTree12Fix19

def sixTree12Fix21 : List (ℕ × Bool) := (140,true) :: sixTree12Fix19

def sixTree12Fix22 : List (ℕ × Bool) := (69,true) :: sixTree12Fix18

def sixTree12Fix23 : List (ℕ × Bool) := (13,true) :: sixTree12Fix17

def sixTree12Fix24 : List (ℕ × Bool) := (133,true) :: sixTree12Fix16

end UnionClosedBoundary.FiniteMask
