import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,2), (1,2)]

def sixTree21Slots : ℕ := 32316514879175786352523496892932805130819629389122835092656776488075521626472240364517267126947911083298954958557581009563892914741594371645185028280706621309747628305913205348760495341068075492777491901160191259284934006675712128834461507390301390766214495375930278858986217539848689593452808208032697986122127310286157762254065804471273818716687879934099969079144129632096707834349781081548761243291617858692031807741552663532747296880788291515493218627903369943630508848963433544251712054207258029804528639428300978914737080614289236497780423891363058095009421526938369201921800469073788246904882038760941904461953
theorem sixTree21Slots_ok : binaryLPSlots 11 sixTree21Shape sixTree21Slots := by decide +kernel

def sixTree21Fix0 : List (ℕ × Bool) := []

def sixTree21Wires0_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (515, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def sixTree21Wires0_1 : List (ℕ × MaskRewire 11) := [
  (517, [0, 2, 1, 3, 4, 8, 9, 10, 5, 6, 7]),
  (518, [2, 0, 1, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1027, [0, 1, 2, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1029, [0, 2, 1, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1030, [2, 0, 1, 3, 4, 8, 9, 10, 5, 7, 6])]

def sixTree21Wires0 : List (ℕ × MaskRewire 11) := sixTree21Wires0_0 ++ sixTree21Wires0_1

def sixTree21Fix1 : List (ℕ × Bool) := (sixTree21Wires0.map (fun q => (q.1,false))) ++ sixTree21Fix0

def sixTree21Wires1_0 : List (ℕ × MaskRewire 11) := [
  (81, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (84, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (145, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (146, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (148, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (529, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7])]

def sixTree21Wires1_1 : List (ℕ × MaskRewire 11) := [
  (530, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (532, [1, 2, 0, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1041, [0, 1, 2, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1042, [1, 0, 2, 3, 4, 8, 9, 10, 5, 7, 6]),
  (1044, [1, 2, 0, 3, 4, 8, 9, 10, 5, 7, 6])]

def sixTree21Wires1 : List (ℕ × MaskRewire 11) := sixTree21Wires1_0 ++ sixTree21Wires1_1

def sixTree21Fix2 : List (ℕ × Bool) := (sixTree21Wires1.map (fun q => (q.1,false))) ++ sixTree21Fix1

def sixTree21Wires2_0 : List (ℕ × MaskRewire 11) := [
  (577, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (578, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (580, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (641, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (642, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (644, [1, 2, 0, 3, 4, 5, 7, 6, 8, 9, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 9])]

def sixTree21Wires2_1 : List (ℕ × MaskRewire 11) := [
  (1090, [1, 0, 2, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1092, [1, 2, 0, 3, 4, 5, 6, 7, 8, 10, 9]),
  (1153, [0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1154, [1, 0, 2, 3, 4, 5, 7, 6, 8, 10, 9]),
  (1156, [1, 2, 0, 3, 4, 5, 7, 6, 8, 10, 9])]

def sixTree21Wires2 : List (ℕ × MaskRewire 11) := sixTree21Wires2_0 ++ sixTree21Wires2_1

def sixTree21Fix3 : List (ℕ × Bool) := (sixTree21Wires2.map (fun q => (q.1,false))) ++ sixTree21Fix2

def sixTree21Wires3_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1537, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1538, [1, 0, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1540, [1, 2, 0, 3, 4, 8, 9, 10, 5, 6, 7])]

def sixTree21Wires3 : List (ℕ × MaskRewire 11) := sixTree21Wires3_0

def sixTree21Fix4 : List (ℕ × Bool) := (sixTree21Wires3.map (fun q => (q.1,false))) ++ sixTree21Fix3

def sixTree21Wires4_0 : List (ℕ × MaskRewire 11) := [
  (88, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (152, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (536, [0, 1, 2, 3, 4, 8, 9, 10, 5, 6, 7]),
  (1048, [0, 1, 2, 3, 4, 8, 9, 10, 5, 7, 6])]

def sixTree21Wires4 : List (ℕ × MaskRewire 11) := sixTree21Wires4_0

def sixTree21Fix5 : List (ℕ × Bool) := (sixTree21Wires4.map (fun q => (q.1,false))) ++ sixTree21Fix4

def sixTree21Fix6 : List (ℕ × Bool) := (88,true) :: sixTree21Fix4

def sixTree21Fix7 : List (ℕ × Bool) := (193,true) :: sixTree21Fix3

def sixTree21Fix8 : List (ℕ × Bool) := (577,true) :: sixTree21Fix2

def sixTree21Fix9 : List (ℕ × Bool) := (81,true) :: sixTree21Fix1

def sixTree21Fix10 : List (ℕ × Bool) := (67,true) :: sixTree21Fix0

end UnionClosedBoundary.FiniteMask
