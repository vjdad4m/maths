import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityFiniteLPBinGeneric

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree18Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,2), (2,0), (2,0)]

def fiveTree18Slots : ℕ := 32317006063786732787483167986165934247577883959405734009266572547987483628593845926620879228959208146772903626835296047017308305936585547022633646442353118255112608666124023031540432914821998105197198304021989898391284599655998505448357447378294534405188259797157294534365365876600047819119006103412041895849799900117600563971030998077135136249286604833326301924666041366672493169559972598285927775594390052099515227065767230775791298161804147051862423561393102496578752146735613513095745817377129286525672168114076533843891300653470824770472816661337558697734267288283805467947274098263152935935935046688437702813825
theorem fiveTree18Slots_ok : binaryLPSlots 11 fiveTree18Shape fiveTree18Slots := by decide +kernel

def fiveTree18Fix0 : List (ℕ × Bool) := []

def fiveTree18Wires0_0 : List (ℕ × MaskRewire 11) := [
  (35, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (37, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (38, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (41, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (42, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (44, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (67, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree18Wires0_1 : List (ℕ × MaskRewire 11) := [
  (69, [0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (70, [2, 0, 1, 3, 4, 6, 5, 7, 8, 9, 10]),
  (73, [0, 2, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (74, [2, 0, 3, 1, 4, 6, 5, 7, 8, 9, 10]),
  (76, [2, 3, 0, 1, 4, 6, 5, 7, 8, 9, 10])]

def fiveTree18Wires0 : List (ℕ × MaskRewire 11) := fiveTree18Wires0_0 ++ fiveTree18Wires0_1

def fiveTree18Fix1 : List (ℕ × Bool) := (fiveTree18Wires0.map (fun q => (q.1,false))) ++ fiveTree18Fix0

def fiveTree18Wires1_0 : List (ℕ × MaskRewire 11) := [
  (385, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (386, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (388, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (392, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (1537, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1538, [1, 0, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1540, [1, 2, 0, 3, 4, 5, 6, 9, 10, 7, 8])]

def fiveTree18Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1544, [1, 2, 3, 0, 4, 5, 6, 9, 10, 7, 8])]

def fiveTree18Wires1 : List (ℕ × MaskRewire 11) := fiveTree18Wires1_0 ++ fiveTree18Wires1_1

def fiveTree18Fix2 : List (ℕ × Bool) := (fiveTree18Wires1.map (fun q => (q.1,false))) ++ fiveTree18Fix1

def fiveTree18Wires2_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree18Wires2 : List (ℕ × MaskRewire 11) := fiveTree18Wires2_0

def fiveTree18Fix3 : List (ℕ × Bool) := (fiveTree18Wires2.map (fun q => (q.1,false))) ++ fiveTree18Fix2

def fiveTree18Wires3_0 : List (ℕ × MaskRewire 11) := [
  (97, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (98, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (100, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (104, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10])]

def fiveTree18Wires3 : List (ℕ × MaskRewire 11) := fiveTree18Wires3_0

def fiveTree18Fix4 : List (ℕ × Bool) := (fiveTree18Wires3.map (fun q => (q.1,false))) ++ fiveTree18Fix3

def fiveTree18Wires4_0 : List (ℕ × MaskRewire 11) := [
  (416, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (448, [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10]),
  (1568, [0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8]),
  (1600, [0, 1, 2, 3, 4, 6, 5, 9, 10, 7, 8])]

def fiveTree18Wires4 : List (ℕ × MaskRewire 11) := fiveTree18Wires4_0

def fiveTree18Fix5 : List (ℕ × Bool) := (fiveTree18Wires4.map (fun q => (q.1,false))) ++ fiveTree18Fix4

def fiveTree18Fix6 : List (ℕ × Bool) := (416,true) :: fiveTree18Fix4

def fiveTree18Fix7 : List (ℕ × Bool) := (97,true) :: fiveTree18Fix3

def fiveTree18Fix8 : List (ℕ × Bool) := (7,true) :: fiveTree18Fix2

def fiveTree18Fix9 : List (ℕ × Bool) := (385,true) :: fiveTree18Fix1

def fiveTree18Fix10 : List (ℕ × Bool) := (35,true) :: fiveTree18Fix0

end UnionClosedBoundary.FiniteMask
