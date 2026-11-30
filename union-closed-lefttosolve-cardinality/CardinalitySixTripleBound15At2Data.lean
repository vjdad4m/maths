import CardinalitySixTriplePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTripleBoundAt2_15Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936908068071859786958233625017789797332918652460948953964804480194713616273729991361881788913500468086159579768785212805915738406575169279010750227176929355638472885818338197298532552611436285739223221139684589265621411795429881725745352373042155029019372094911939568219708728031093207674151149642734301035844922890014906732644428659018194119458953914921762279707711770239162252620232142528441495628852366898725574149215093175790114498607092970031884217673857
theorem sixTripleBoundAt2_15Slots_ok : binaryLPSlots 11 sixLargeShape sixTripleBoundAt2_15Slots := by decide +kernel

def sixTripleBoundAt2_15Fix0 : List (ℕ × Bool) := sixTripleFixed 4008636143

def sixTripleBoundAt2_15Wires0_0 : List (ℕ × MaskRewire 11) := [
  (73, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (74, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (81, [0, 1, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (82, [1, 0, 2, 4, 3, 5, 6, 7, 8, 9, 10]),
  (137, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (138, [1, 0, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (145, [0, 1, 2, 4, 3, 5, 7, 6, 8, 9, 10])]

def sixTripleBoundAt2_15Wires0_1 : List (ℕ × MaskRewire 11) := [
  (146, [1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10]),
  (265, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (266, [1, 0, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (273, [0, 1, 2, 4, 3, 5, 7, 8, 6, 9, 10]),
  (274, [1, 0, 2, 4, 3, 5, 7, 8, 6, 9, 10]),
  (521, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10]),
  (522, [1, 0, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def sixTripleBoundAt2_15Wires0_2 : List (ℕ × MaskRewire 11) := [
  (529, [0, 1, 2, 4, 3, 5, 7, 8, 9, 6, 10]),
  (530, [1, 0, 2, 4, 3, 5, 7, 8, 9, 6, 10]),
  (1033, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1034, [1, 0, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1041, [0, 1, 2, 4, 3, 5, 7, 8, 9, 10, 6]),
  (1042, [1, 0, 2, 4, 3, 5, 7, 8, 9, 10, 6])]

def sixTripleBoundAt2_15Wires0 : List (ℕ × MaskRewire 11) := sixTripleBoundAt2_15Wires0_0 ++ sixTripleBoundAt2_15Wires0_1 ++ sixTripleBoundAt2_15Wires0_2

def sixTripleBoundAt2_15Fix1 : List (ℕ × Bool) := (sixTripleBoundAt2_15Wires0.map (fun q => (q.1,false))) ++ sixTripleBoundAt2_15Fix0

def sixTripleBoundAt2_15Wires1_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (577, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10])]

def sixTripleBoundAt2_15Wires1_1 : List (ℕ × MaskRewire 11) := [
  (578, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (641, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (642, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (769, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (770, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1090, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7])]

def sixTripleBoundAt2_15Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1153, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1154, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1281, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1282, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1537, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1538, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def sixTripleBoundAt2_15Wires1 : List (ℕ × MaskRewire 11) := sixTripleBoundAt2_15Wires1_0 ++ sixTripleBoundAt2_15Wires1_1 ++ sixTripleBoundAt2_15Wires1_2

def sixTripleBoundAt2_15Fix2 : List (ℕ × Bool) := (sixTripleBoundAt2_15Wires1.map (fun q => (q.1,false))) ++ sixTripleBoundAt2_15Fix1

def sixTripleBoundAt2_15Fix3 : List (ℕ × Bool) := (193,true) :: sixTripleBoundAt2_15Fix1

def sixTripleBoundAt2_15Fix4 : List (ℕ × Bool) := (73,true) :: sixTripleBoundAt2_15Fix0

end UnionClosedBoundary.FiniteMask
