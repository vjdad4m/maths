import CardinalitySixTriplePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_6Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936908068071859786958233625017789797332918652460948953964804480194713616273729991361881788913500468086159579768785212805915738406575169279010750227176929355638472885818338197298532552611436285739223221139684589265621411795429881725745352373042155029019372094911939568219708728031093207674151149642734301035844922890014906732644428659018194119458953914921762279707711770239162252620232142528441495628852366898725574149215093175790114498607092970031884217673857
theorem sixPairBoundAt3_6Slots_ok : binaryLPSlots 11 sixLargeShape sixPairBoundAt3_6Slots := by decide +kernel

def sixPairBoundAt3_6Fix0 : List (ℕ × Bool) := sixTripleFixed 3907583743

def sixPairBoundAt3_6Wires0_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (321, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (322, [1, 0, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [1, 2, 0, 3, 4, 5, 6, 8, 7, 9, 10]),
  (385, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10])]

def sixPairBoundAt3_6Wires0_1 : List (ℕ × MaskRewire 11) := [
  (386, [1, 0, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 8, 6, 7, 9, 10]),
  (577, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (578, [1, 0, 2, 3, 4, 5, 6, 8, 9, 7, 10]),
  (580, [1, 2, 0, 3, 4, 5, 6, 8, 9, 7, 10]),
  (641, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (642, [1, 0, 2, 3, 4, 5, 8, 6, 9, 7, 10])]

def sixPairBoundAt3_6Wires0_2 : List (ℕ × MaskRewire 11) := [
  (644, [1, 2, 0, 3, 4, 5, 8, 6, 9, 7, 10]),
  (769, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (770, [1, 0, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (772, [1, 2, 0, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1089, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1090, [1, 0, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1092, [1, 2, 0, 3, 4, 5, 6, 8, 9, 10, 7])]

def sixPairBoundAt3_6Wires0_3 : List (ℕ × MaskRewire 11) := [
  (1153, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1154, [1, 0, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1156, [1, 2, 0, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1281, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1282, [1, 0, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1284, [1, 2, 0, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1537, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7])]

def sixPairBoundAt3_6Wires0_4 : List (ℕ × MaskRewire 11) := [
  (1538, [1, 0, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1540, [1, 2, 0, 3, 4, 5, 8, 9, 10, 6, 7])]

def sixPairBoundAt3_6Wires0 : List (ℕ × MaskRewire 11) := sixPairBoundAt3_6Wires0_0 ++ sixPairBoundAt3_6Wires0_1 ++ sixPairBoundAt3_6Wires0_2 ++ sixPairBoundAt3_6Wires0_3 ++ sixPairBoundAt3_6Wires0_4

def sixPairBoundAt3_6Fix1 : List (ℕ × Bool) := (sixPairBoundAt3_6Wires0.map (fun q => (q.1,false))) ++ sixPairBoundAt3_6Fix0

def sixPairBoundAt3_6Fix2 : List (ℕ × Bool) := (193,true) :: sixPairBoundAt3_6Fix0

end UnionClosedBoundary.FiniteMask
