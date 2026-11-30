import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,1), (2,0), (2,0)]

def sixTree6Slots : ℕ := 32317006071311007298962968279540718385743779248991419833121975088863624181652161385384831625905958344499645223762372882800473562470637092675804258895870712492900096840088559829100970077503531142260474004471692058619708305035441927758312109611244748215688648737948179514623367743608420220741446597150597397792842140388876610555308711329629972261382771380860972740776934624658048791220043382461614483148669109046984339023978671962744589006056356689141219924987009895898197554550354519625368768198429577405391822613305990884519098448960353677100471345191845292368833097229191055072409316961225502096670691529976573388929
theorem sixTree6Slots_ok : binaryLPSlots 11 sixTree6Shape sixTree6Slots := by decide +kernel

def sixTree6Fix0 : List (ℕ × Bool) := []

def sixTree6Wires0_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (400, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def sixTree6Wires0_1 : List (ℕ × MaskRewire 11) := [
  (1540, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 9, 10, 7, 8]),
  (1552, [1, 2, 3, 4, 0, 5, 6, 9, 10, 7, 8])]

def sixTree6Wires0 : List (ℕ × MaskRewire 11) := sixTree6Wires0_0 ++ sixTree6Wires0_1

def sixTree6Fix1 : List (ℕ × Bool) := (sixTree6Wires0.map (fun q => (q.1,false))) ++ sixTree6Fix0

def sixTree6Wires1_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires1_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires1 : List (ℕ × MaskRewire 11) := sixTree6Wires1_0 ++ sixTree6Wires1_1

def sixTree6Fix2 : List (ℕ × Bool) := (sixTree6Wires1.map (fun q => (q.1,false))) ++ sixTree6Fix1

def sixTree6Wires2_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires2_1 : List (ℕ × MaskRewire 11) := [
  (82, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (84, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (88, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires2 : List (ℕ × MaskRewire 11) := sixTree6Wires2_0 ++ sixTree6Wires2_1

def sixTree6Fix3 : List (ℕ × Bool) := (sixTree6Wires2.map (fun q => (q.1,false))) ++ sixTree6Fix2

def sixTree6Wires3_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (112, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires3 : List (ℕ × MaskRewire 11) := sixTree6Wires3_0

def sixTree6Fix4 : List (ℕ × Bool) := (sixTree6Wires3.map (fun q => (q.1,false))) ++ sixTree6Fix3

def sixTree6Wires4_0 : List (ℕ × MaskRewire 11) := [
  (448, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1600, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8])]

def sixTree6Wires4 : List (ℕ × MaskRewire 11) := sixTree6Wires4_0

def sixTree6Fix5 : List (ℕ × Bool) := (sixTree6Wires4.map (fun q => (q.1,false))) ++ sixTree6Fix4

def sixTree6Wires5_0 : List (ℕ × MaskRewire 11) := [
  (387, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (389, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (390, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (393, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (394, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (396, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (401, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree6Wires5_1 : List (ℕ × MaskRewire 11) := [
  (402, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (404, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (408, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1539, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1541, [0, 2, 1, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1542, [2, 0, 1, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1545, [0, 2, 3, 1, 4, 5, 6, 9, 10, 7, 8])]

def sixTree6Wires5_2 : List (ℕ × MaskRewire 11) := [
  (1546, [2, 0, 3, 1, 4, 5, 6, 9, 10, 7, 8]),
  (1548, [2, 3, 0, 1, 4, 5, 6, 9, 10, 7, 8]),
  (1553, [0, 2, 3, 4, 1, 5, 6, 9, 10, 7, 8]),
  (1554, [2, 0, 3, 4, 1, 5, 6, 9, 10, 7, 8]),
  (1556, [2, 3, 0, 4, 1, 5, 6, 9, 10, 7, 8]),
  (1560, [2, 3, 4, 0, 1, 5, 6, 9, 10, 7, 8])]

def sixTree6Wires5 : List (ℕ × MaskRewire 11) := sixTree6Wires5_0 ++ sixTree6Wires5_1 ++ sixTree6Wires5_2

def sixTree6Fix6 : List (ℕ × Bool) := (sixTree6Wires5.map (fun q => (q.1,false))) ++ sixTree6Fix5

def sixTree6Fix7 : List (ℕ × Bool) := (387,true) :: sixTree6Fix5

def sixTree6Fix8 : List (ℕ × Bool) := (448,true) :: sixTree6Fix4

def sixTree6Fix9 : List (ℕ × Bool) := (97,true) :: sixTree6Fix3

def sixTree6Fix10 : List (ℕ × Bool) := (67,true) :: sixTree6Fix2

def sixTree6Fix11 : List (ℕ × Bool) := (7,true) :: sixTree6Fix1

def sixTree6Fix12 : List (ℕ × Bool) := (385,true) :: sixTree6Fix0

end UnionClosedBoundary.FiniteMask
