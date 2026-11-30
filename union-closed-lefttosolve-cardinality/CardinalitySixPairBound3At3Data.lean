import CardinalitySixTriplePatterns
import CardinalityFixedWitnessTree
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_3Slots : ℕ := 32317006071311007298962968279540718385743779249013532025977814927265418155473863564923148252728620067025631888179711202666879006157272580407903395267699928242936908068071859786958233625017789797332918652460948953964804480194713616273729991361881788913500468086159579768785212805915738406575169279010750227176929355638472885818338197298532552611436285739223221139684589265621411795429881725745352373042155029019372094911939568219708728031093207674151149642734301035844922890014906732644428659018194119458953914921762279707711770239162252620232142528441495628852366898725574149215093175790114498607092970031884217673857
theorem sixPairBoundAt3_3Slots_ok : binaryLPSlots 11 sixLargeShape sixPairBoundAt3_3Slots := by decide +kernel

def sixPairBoundAt3_3Fix0 : List (ℕ × Bool) := sixTripleFixed 3903519999

def sixPairBoundAt3_3Wires0_0 : List (ℕ × MaskRewire 11) := [
  (194, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (322, [0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10]),
  (324, [0, 2, 1, 3, 4, 5, 6, 8, 7, 9, 10]),
  (386, [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 10]),
  (388, [0, 2, 1, 3, 4, 5, 8, 6, 7, 9, 10]),
  (578, [0, 1, 2, 3, 4, 5, 6, 8, 9, 7, 10])]

def sixPairBoundAt3_3Wires0_1 : List (ℕ × MaskRewire 11) := [
  (580, [0, 2, 1, 3, 4, 5, 6, 8, 9, 7, 10]),
  (642, [0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10]),
  (644, [0, 2, 1, 3, 4, 5, 8, 6, 9, 7, 10]),
  (770, [0, 1, 2, 3, 4, 5, 8, 9, 6, 7, 10]),
  (772, [0, 2, 1, 3, 4, 5, 8, 9, 6, 7, 10]),
  (1090, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 7]),
  (1092, [0, 2, 1, 3, 4, 5, 6, 8, 9, 10, 7])]

def sixPairBoundAt3_3Wires0_2 : List (ℕ × MaskRewire 11) := [
  (1154, [0, 1, 2, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1156, [0, 2, 1, 3, 4, 5, 8, 6, 9, 10, 7]),
  (1282, [0, 1, 2, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1284, [0, 2, 1, 3, 4, 5, 8, 9, 6, 10, 7]),
  (1538, [0, 1, 2, 3, 4, 5, 8, 9, 10, 6, 7]),
  (1540, [0, 2, 1, 3, 4, 5, 8, 9, 10, 6, 7])]

def sixPairBoundAt3_3Wires0 : List (ℕ × MaskRewire 11) := sixPairBoundAt3_3Wires0_0 ++ sixPairBoundAt3_3Wires0_1 ++ sixPairBoundAt3_3Wires0_2

def sixPairBoundAt3_3Fix1 : List (ℕ × Bool) := (sixPairBoundAt3_3Wires0.map (fun q => (q.1,false))) ++ sixPairBoundAt3_3Fix0

def sixPairBoundAt3_3Wires1_0 : List (ℕ × MaskRewire 11) := [
  (67, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (69, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (131, [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10]),
  (133, [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10]),
  (259, [0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10]),
  (261, [0, 2, 1, 3, 4, 5, 7, 8, 6, 9, 10]),
  (515, [0, 1, 2, 3, 4, 5, 7, 8, 9, 6, 10])]

def sixPairBoundAt3_3Wires1_1 : List (ℕ × MaskRewire 11) := [
  (517, [0, 2, 1, 3, 4, 5, 7, 8, 9, 6, 10]),
  (1027, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 6]),
  (1029, [0, 2, 1, 3, 4, 5, 7, 8, 9, 10, 6])]

def sixPairBoundAt3_3Wires1 : List (ℕ × MaskRewire 11) := sixPairBoundAt3_3Wires1_0 ++ sixPairBoundAt3_3Wires1_1

def sixPairBoundAt3_3Fix2 : List (ℕ × Bool) := (sixPairBoundAt3_3Wires1.map (fun q => (q.1,false))) ++ sixPairBoundAt3_3Fix1

def sixPairBoundAt3_3Fix3 : List (ℕ × Bool) := (67,true) :: sixPairBoundAt3_3Fix1

def sixPairBoundAt3_3Fix4 : List (ℕ × Bool) := (194,true) :: sixPairBoundAt3_3Fix0

end UnionClosedBoundary.FiniteMask
