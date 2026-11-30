import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,1), (1,2), (2,0)]

def sixTree16Slots : ℕ := 32317006063786732789235049663702187837845005840633194438877343501223189922849158059820296845214784899875477026314337875127809554012992526827726259327695173137919329842506344231435223504918704993196270800232896107421255883663832612163492797418702366520634617933862800010511330401743598781962149962466918583815677352649712333628844989668818668101331141917576607118086151753186043419539921488065204335027975059307841055723947137172967676248134435635845680694040418761670859895711002905780533390547213170789746369695803448295840705005351994376603550961468386576170565759136235174911786533337184504251843106281965955901569
theorem sixTree16Slots_ok : binaryLPSlots 11 sixTree16Shape sixTree16Slots := by decide +kernel

def sixTree16Fix0 : List (ℕ × Bool) := []

def sixTree16Wires0_0 : List (ℕ × MaskRewire 11) := [
  (131, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (134, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (137, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (138, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (140, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10])]

def sixTree16Wires0_1 : List (ℕ × MaskRewire 11) := [
  (261, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (262, [2, 0, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (265, [0, 2, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (266, [2, 0, 3, 1, 4, 5, 6, 8, 7, 9, 10]),
  (268, [2, 3, 0, 1, 4, 5, 6, 8, 7, 9, 10])]

def sixTree16Wires0 : List (ℕ × MaskRewire 11) := sixTree16Wires0_0 ++ sixTree16Wires0_1

def sixTree16Fix1 : List (ℕ × Bool) := (sixTree16Wires0.map (fun q => (q.1,false))) ++ sixTree16Fix0

def sixTree16Wires1_0 : List (ℕ × MaskRewire 11) := [
  (161, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (162, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (164, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (168, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (289, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (290, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (292, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10])]

def sixTree16Wires1_1 : List (ℕ × MaskRewire 11) := [
  (296, [1, 2, 3, 0, 4, 5, 6, 8, 7, 9, 10])]

def sixTree16Wires1 : List (ℕ × MaskRewire 11) := sixTree16Wires1_0 ++ sixTree16Wires1_1

def sixTree16Fix2 : List (ℕ × Bool) := (sixTree16Wires1.map (fun q => (q.1,false))) ++ sixTree16Fix1

def sixTree16Wires2_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10])]

def sixTree16Wires2 : List (ℕ × MaskRewire 11) := sixTree16Wires2_0

def sixTree16Fix3 : List (ℕ × Bool) := (sixTree16Wires2.map (fun q => (q.1,false))) ++ sixTree16Fix2

def sixTree16Wires3_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])]

def sixTree16Wires3 : List (ℕ × MaskRewire 11) := sixTree16Wires3_0

def sixTree16Fix4 : List (ℕ × Bool) := (sixTree16Wires3.map (fun q => (q.1,false))) ++ sixTree16Fix3

def sixTree16Wires4_0 : List (ℕ × MaskRewire 11) := [
  (49, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (50, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (52, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (56, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sixTree16Wires4 : List (ℕ × MaskRewire 11) := sixTree16Wires4_0

def sixTree16Fix5 : List (ℕ × Bool) := (sixTree16Wires4.map (fun q => (q.1,false))) ++ sixTree16Fix4

def sixTree16Wires5_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sixTree16Wires5 : List (ℕ × MaskRewire 11) := sixTree16Wires5_0

def sixTree16Fix6 : List (ℕ × Bool) := (sixTree16Wires5.map (fun q => (q.1,false))) ++ sixTree16Fix5

def sixTree16Wires6_0 : List (ℕ × MaskRewire 11) := [
  (1537, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1544, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def sixTree16Wires6 : List (ℕ × MaskRewire 11) := sixTree16Wires6_0

def sixTree16Fix7 : List (ℕ × Bool) := (sixTree16Wires6.map (fun q => (q.1,false))) ++ sixTree16Fix6

def sixTree16Fix8 : List (ℕ × Bool) := (1537,true) :: sixTree16Fix6

def sixTree16Fix9 : List (ℕ × Bool) := (385,true) :: sixTree16Fix5

def sixTree16Fix10 : List (ℕ × Bool) := (49,true) :: sixTree16Fix4

def sixTree16Fix11 : List (ℕ × Bool) := (7,true) :: sixTree16Fix3

def sixTree16Fix12 : List (ℕ × Bool) := (35,true) :: sixTree16Fix2

def sixTree16Fix13 : List (ℕ × Bool) := (161,true) :: sixTree16Fix1

def sixTree16Fix14 : List (ℕ × Bool) := (131,true) :: sixTree16Fix0

end UnionClosedBoundary.FiniteMask
