import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (1,1), (1,2)]

def sevenTree11Slots : ℕ := 32317006063786732789235049663702187837845005840633194438877343501223189922849437154931859716688241652077123357320894734339714546898030353506190492084809556944468328569044451804731604468374989621023644381309011110213028598911535766249096771324179641936258304760978198047873844548401112898526871125048398326210600124954442272005893236376403470605326484107240315989265307486200693251620536467228171713148472251718519333652705194514244434265668116531147265759524870748032140062188081964158300685185968246625892946150932444853328980778341429359317522590458299305376732770059173241270800923926034428133507586409740575500417
theorem sevenTree11Slots_ok : binaryLPSlots 11 sevenTree11Shape sevenTree11Slots := by decide +kernel

def sevenTree11Fix0 : List (ℕ × Bool) := []

def sevenTree11Wires0_0 : List (ℕ × MaskRewire 11) := [
  (545, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (546, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (548, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (552, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (641, [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (642, [1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (644, [1, 2, 0, 3, 6, 7, 4, 5, 8, 9, 10])]

def sevenTree11Wires0_1 : List (ℕ × MaskRewire 11) := [
  (648, [1, 2, 3, 0, 6, 7, 4, 5, 8, 9, 10]),
  (1057, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1058, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1060, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1064, [1, 2, 3, 0, 4, 5, 6, 7, 8, 10, 9]),
  (1153, [0, 1, 2, 3, 6, 7, 4, 5, 8, 10, 9]),
  (1154, [1, 0, 2, 3, 6, 7, 4, 5, 8, 10, 9])]

def sevenTree11Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1156, [1, 2, 0, 3, 6, 7, 4, 5, 8, 10, 9]),
  (1160, [1, 2, 3, 0, 6, 7, 4, 5, 8, 10, 9])]

def sevenTree11Wires0 : List (ℕ × MaskRewire 11) := sevenTree11Wires0_0 ++ sevenTree11Wires0_1 ++ sevenTree11Wires0_2

def sevenTree11Fix1 : List (ℕ × Bool) := (sevenTree11Wires0.map (fun q => (q.1,false))) ++ sevenTree11Fix0

def sevenTree11Wires1_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10])]

def sevenTree11Wires1_1 : List (ℕ × MaskRewire 11) := [
  (133, [0, 2, 1, 3, 6, 7, 4, 5, 8, 9, 10]),
  (134, [2, 0, 1, 3, 6, 7, 4, 5, 8, 9, 10]),
  (137, [0, 2, 3, 1, 6, 7, 4, 5, 8, 9, 10]),
  (138, [2, 0, 3, 1, 6, 7, 4, 5, 8, 9, 10]),
  (140, [2, 3, 0, 1, 6, 7, 4, 5, 8, 9, 10])]

def sevenTree11Wires1 : List (ℕ × MaskRewire 11) := sevenTree11Wires1_0 ++ sevenTree11Wires1_1

def sevenTree11Fix2 : List (ℕ × Bool) := (sevenTree11Wires1.map (fun q => (q.1,false))) ++ sevenTree11Fix1

def sevenTree11Wires2_0 : List (ℕ × MaskRewire 11) := [
  (515, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (517, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (518, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (521, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (522, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (524, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def sevenTree11Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 10, 9]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 10, 9])]

def sevenTree11Wires2 : List (ℕ × MaskRewire 11) := sevenTree11Wires2_0 ++ sevenTree11Wires2_1

def sevenTree11Fix3 : List (ℕ × Bool) := (sevenTree11Wires2.map (fun q => (q.1,false))) ++ sevenTree11Fix2

def sevenTree11Wires3_0 : List (ℕ × MaskRewire 11) := [
  (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (56, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (193, [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (194, [1, 0, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (196, [1, 2, 0, 3, 6, 7, 4, 5, 8, 9, 10])]

def sevenTree11Wires3_1 : List (ℕ × MaskRewire 11) := [
  (200, [1, 2, 3, 0, 6, 7, 4, 5, 8, 9, 10])]

def sevenTree11Wires3 : List (ℕ × MaskRewire 11) := sevenTree11Wires3_0 ++ sevenTree11Wires3_1

def sevenTree11Fix4 : List (ℕ × Bool) := (sevenTree11Wires3.map (fun q => (q.1,false))) ++ sevenTree11Fix3

def sevenTree11Wires4_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])]

def sevenTree11Wires4 : List (ℕ × MaskRewire 11) := sevenTree11Wires4_0

def sevenTree11Fix5 : List (ℕ × Bool) := (sevenTree11Wires4.map (fun q => (q.1,false))) ++ sevenTree11Fix4

def sevenTree11Wires5_0 : List (ℕ × MaskRewire 11) := [
  (161, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (168, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sevenTree11Wires5 : List (ℕ × MaskRewire 11) := sevenTree11Wires5_0

def sevenTree11Fix6 : List (ℕ × Bool) := (sevenTree11Wires5.map (fun q => (q.1,false))) ++ sevenTree11Fix5

def sevenTree11Wires6_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sevenTree11Wires6 : List (ℕ × MaskRewire 11) := sevenTree11Wires6_0

def sevenTree11Fix7 : List (ℕ × Bool) := (sevenTree11Wires6.map (fun q => (q.1,false))) ++ sevenTree11Fix6

def sevenTree11Wires7_0 : List (ℕ × MaskRewire 11) := [
  (560, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (704, [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10]),
  (1072, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1216, [0, 1, 2, 3, 6, 7, 4, 5, 8, 10, 9])]

def sevenTree11Wires7 : List (ℕ × MaskRewire 11) := sevenTree11Wires7_0

def sevenTree11Fix8 : List (ℕ × Bool) := (sevenTree11Wires7.map (fun q => (q.1,false))) ++ sevenTree11Fix7

def sevenTree11Fix9 : List (ℕ × Bool) := (560,true) :: sevenTree11Fix7

def sevenTree11Fix10 : List (ℕ × Bool) := (1537,true) :: sevenTree11Fix6

def sevenTree11Fix11 : List (ℕ × Bool) := (161,true) :: sevenTree11Fix5

def sevenTree11Fix12 : List (ℕ × Bool) := (7,true) :: sevenTree11Fix4

def sevenTree11Fix13 : List (ℕ × Bool) := (49,true) :: sevenTree11Fix3

def sevenTree11Fix14 : List (ℕ × Bool) := (515,true) :: sevenTree11Fix2

def sevenTree11Fix15 : List (ℕ × Bool) := (35,true) :: sevenTree11Fix1

def sevenTree11Fix16 : List (ℕ × Bool) := (545,true) :: sevenTree11Fix0

end UnionClosedBoundary.FiniteMask
