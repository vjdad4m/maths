import CardinalityElevenFiveCubePatterns
import CardinalityFiniteOmissionProofTree
import CardinalityElevenLPFast
import CardinalityOrbitSortedCheck

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree0Shape : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (2,0), (2,1)]

def sixTree0Slots : ℕ := 32317006071311007298962968279132820423223593024363796434445189712767965957466855032224839428819539029694444395661329807258824866414441664999551322776332462901558759337389282031540163198559812785136319415061696454799546589806749578933926354386246165577724864141717959831327038621850406487375419393510340224718023063631395260335834793629976031477457226742102025528959719979008471904680313580912435995259835368927577355225654449928105157707611491350673205552808364567856273881492986513281785461917684260193939412217316508622148551444322988876318705935084628262847010396594757849841386218454020319371027568239452447369345
theorem sixTree0Slots_ok : binaryLPSlots 11 sixTree0Shape sixTree0Slots := by decide +kernel

def sixTree0Fix0 : List (ℕ × Bool) := []

def sixTree0Wires0_0 : List (ℕ × MaskRewire 11) := [
  (7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (11, [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10]),
  (13, [0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (14, [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10]),
  (19, [0, 1, 3, 4, 2, 5, 6, 7, 8, 9, 10]),
  (21, [0, 3, 1, 4, 2, 5, 6, 7, 8, 9, 10]),
  (22, [3, 0, 1, 4, 2, 5, 6, 7, 8, 9, 10])]

def sixTree0Wires0_1 : List (ℕ × MaskRewire 11) := [
  (25, [0, 3, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (26, [3, 0, 4, 1, 2, 5, 6, 7, 8, 9, 10]),
  (28, [3, 4, 0, 1, 2, 5, 6, 7, 8, 9, 10]),
  (35, [0, 1, 3, 4, 5, 2, 6, 7, 8, 9, 10]),
  (37, [0, 3, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (38, [3, 0, 1, 4, 5, 2, 6, 7, 8, 9, 10]),
  (41, [0, 3, 4, 1, 5, 2, 6, 7, 8, 9, 10])]

def sixTree0Wires0_2 : List (ℕ × MaskRewire 11) := [
  (42, [3, 0, 4, 1, 5, 2, 6, 7, 8, 9, 10]),
  (44, [3, 4, 0, 1, 5, 2, 6, 7, 8, 9, 10]),
  (49, [0, 3, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (50, [3, 0, 4, 5, 1, 2, 6, 7, 8, 9, 10]),
  (52, [3, 4, 0, 5, 1, 2, 6, 7, 8, 9, 10]),
  (56, [3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10])]

def sixTree0Wires0 : List (ℕ × MaskRewire 11) := sixTree0Wires0_0 ++ sixTree0Wires0_1 ++ sixTree0Wires0_2

def sixTree0Fix1 : List (ℕ × Bool) := (sixTree0Wires0.map (fun q => (q.1,false))) ++ sixTree0Fix0

def sixTree0Wires1_0 : List (ℕ × MaskRewire 11) := [
  (1027, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1029, [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1030, [2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 10]),
  (1033, [0, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1034, [2, 0, 3, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1036, [2, 3, 0, 1, 4, 5, 6, 7, 8, 9, 10]),
  (1041, [0, 2, 3, 4, 1, 5, 6, 7, 8, 9, 10])]

def sixTree0Wires1_1 : List (ℕ × MaskRewire 11) := [
  (1042, [2, 0, 3, 4, 1, 5, 6, 7, 8, 9, 10]),
  (1044, [2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 10]),
  (1048, [2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10]),
  (1057, [0, 2, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1058, [2, 0, 3, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1060, [2, 3, 0, 4, 5, 1, 6, 7, 8, 9, 10]),
  (1064, [2, 3, 4, 0, 5, 1, 6, 7, 8, 9, 10])]

def sixTree0Wires1_2 : List (ℕ × MaskRewire 11) := [
  (1072, [2, 3, 4, 5, 0, 1, 6, 7, 8, 9, 10])]

def sixTree0Wires1 : List (ℕ × MaskRewire 11) := sixTree0Wires1_0 ++ sixTree0Wires1_1 ++ sixTree0Wires1_2

def sixTree0Fix2 : List (ℕ × Bool) := (sixTree0Wires1.map (fun q => (q.1,false))) ++ sixTree0Fix1

def sixTree0Wires2_0 : List (ℕ × MaskRewire 11) := [
  (193, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (194, [1, 0, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
  (196, [1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]),
  (200, [1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10]),
  (208, [1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10]),
  (224, [1, 2, 3, 4, 5, 0, 6, 7, 8, 9, 10])]

def sixTree0Wires2 : List (ℕ × MaskRewire 11) := sixTree0Wires2_0

def sixTree0Fix3 : List (ℕ × Bool) := (sixTree0Wires2.map (fun q => (q.1,false))) ++ sixTree0Fix2

def sixTree0Fix4 : List (ℕ × Bool) := (193,true) :: sixTree0Fix2

def sixTree0Fix5 : List (ℕ × Bool) := (1027,true) :: sixTree0Fix1

def sixTree0Fix6 : List (ℕ × Bool) := (7,true) :: sixTree0Fix0

end UnionClosedBoundary.FiniteMask
